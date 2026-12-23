import Canon.Lemmas.MainEquivalence.Kunneth.ExteriorSections

/-!
# Objects whose pushforwards depend on sections

Let `p` and `w` be the pullbacks from the two factors of a product over a base.  Suppose that the
pushforward of `K ⊗ w F` to the first factor is the value of a functor `H` at the sections of `F`,
naturally in `F`.  Then there is a map to `K` from the pullback of the value of `H` at the unit,
which gives isomorphisms of pushforwards for all `F` whose sections are sums of copies of the unit.

## Main results

* `MainEquivalence.MapsInDegreeZero.exists_isColimit`: sums of copies of an object.
* `MainEquivalence.exists_isIso_map_whiskerRight`: the map to `K`.
-/

universe v'

open CategoryTheory Limits MonoidalCategory Functor.OplaxMonoidal

namespace MainEquivalence

open Classical in
/-- A sum of shifts of `v` to which `v` maps in degree zero only is a sum of copies of `v`. -/
theorem MapsInDegreeZero.exists_isColimit {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {v V : C} (h : MapsInDegreeZero v V) {J : Type v'}
    {n : J → ℤ} {i : ∀ j, v⟦n j⟧ ⟶ V} (hi : IsColimit (Cofan.mk V i)) :
    ∃ (J' : Type v') (x : J' → (v ⟶ V)), Nonempty (IsColimit (Cofan.mk V x)) := by
  have h₀ (j) (hj : n j ≠ 0) : i j = 0 := by
    refine (shiftFunctor C (-n j)).map_injective ?_
    rw [Functor.map_zero, ← cancel_epi ((shiftFunctorCompIsoId C _ _ (add_neg_cancel _)).inv.app v),
      comp_zero]
    exact h _ (neg_ne_zero.2 hj) _
  let d {X : C} (t : {j // n j = 0} → (v ⟶ X)) (j : J) : v⟦n j⟧ ⟶ X :=
    if hj : n j = 0 then (shiftFunctorZero' C _ hj).hom.app v ≫ t ⟨j, hj⟩ else 0
  have hd {X : C} (t : {j // n j = 0} → (v ⟶ X)) (j : {j // n j = 0}) :
      (shiftFunctorZero' C _ j.2).inv.app v ≫ d t j = t j := by simp [d, j.2]
  refine ⟨{j // n j = 0}, fun j => (shiftFunctorZero' C _ j.2).inv.app v ≫ i j,
    ⟨Cofan.IsColimit.mk _ (fun t => Cofan.IsColimit.desc hi (d t.inj)) (fun t j => ?_)
      fun t m hm => Cofan.IsColimit.hom_ext hi _ _ fun j => ?_⟩⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg _ (Cofan.IsColimit.fac hi _ j.1)).trans (hd t.inj j))
  · rw [Cofan.IsColimit.fac]
    obtain hj | hj := eq_or_ne (n j) 0
    · rw [← cancel_epi ((shiftFunctorZero' C _ hj).inv.app v)]
      exact (Category.assoc _ _ _).symm.trans ((hm ⟨j, hj⟩).trans (hd t.inj ⟨j, hj⟩).symm)
    · exact (congrArg (· ≫ m) (h₀ j hj)).trans (zero_comp.trans (by simp [d, hj]))

/-- Let `V` be a sum of copies of `v`.  A map between the values of two functors at `V` that
respects the inclusions is an isomorphism. -/
theorem isIso_of_isColimit_cofan {P C : Type*} [Category* P] [Category* C] {J : Type*} {v V : P}
    {x : J → (v ⟶ V)} (hx : IsColimit (Cofan.mk V x)) {G G' : P ⥤ C}
    [PreservesColimitsOfShape (Discrete J) G] [PreservesColimitsOfShape (Discrete J) G']
    (i : G'.obj v ≅ G.obj v) {m : G.obj V ⟶ G'.obj V}
    (h : ∀ j, i.hom ≫ G.map (x j) ≫ m = G'.map (x j)) : IsIso m := by
  let c := isColimitCofanMkObjOfIsColimit G _ _ hx
  let c' := isColimitCofanMkObjOfIsColimit G' _ _ hx
  let n : G'.obj V ⟶ G.obj V := Cofan.IsColimit.desc c' fun j => i.hom ≫ G.map (x j)
  have hn (j) : G'.map (x j) ≫ n = i.hom ≫ G.map (x j) := Cofan.IsColimit.fac c' _ j
  refine ⟨n, Cofan.IsColimit.hom_ext c _ _ fun j => ?_, Cofan.IsColimit.hom_ext c' _ _ fun j => ?_⟩
  · rw [← cancel_epi i.hom]
    change i.hom ≫ G.map (x j) ≫ m ≫ n = i.hom ≫ G.map (x j) ≫ 𝟙 _
    rw [reassoc_of% h j, hn, Category.comp_id]
  · change G'.map (x j) ≫ n ≫ m = G'.map (x j) ≫ 𝟙 _
    rw [reassoc_of% hn j, h, Category.comp_id]

variable {P C Q Z : Type*} [Category* P] [Category* C] [Category* Q] [Category* Z]
  [MonoidalCategory C] [MonoidalCategory Z] {S : P ⥤ C} {p : C ⥤ Z} [p.Monoidal] {A : P ⥤ Q}
  {w : Q ⥤ Z} (e : S ⋙ p ≅ A ⋙ w) {Γ : Q ⥤ P} (adjA : A ⊣ Γ) {R : Z ⥤ C} (adj : p ⊣ R)
  [∀ F, IsIso (adjA.exchangeMap adj e.hom F)] [∀ N F, IsIso (adj.projectionMap N F)]
  {v : P} (s : S.obj v ≅ 𝟙_ C) {K : Z} {H : P ⥤ C} (ψ : w ⋙ tensorLeft K ⋙ R ≅ Γ ⋙ H)
  [∀ J : Type v', PreservesColimitsOfShape (Discrete J) H]
  [∀ J : Type v', PreservesColimitsOfShape (Discrete J) (S ⋙ tensorLeft (H.obj v))]

include e adjA adj s ψ

/-- **Pushforwards that depend on the sections of one factor** are those of a pullback from the
other factor, if the sections are sums of copies of the unit. -/
theorem exists_isIso_map_whiskerRight : ∃ u : p.obj (H.obj v) ⟶ K, ∀ (F : Q) {J : Type v'}
    (x : J → (v ⟶ Γ.obj F)), IsColimit (Cofan.mk _ x) → IsIso (R.map (u ▷ w.obj F)) := by
  let N := H.obj v
  let i : 𝟙_ Z ≅ w.obj (A.obj v) := Functor.Monoidal.εIso p ≪≫ p.mapIso s.symm ≪≫ e.app v
  let y : N ⟶ R.obj (K ⊗ w.obj (A.obj v)) := H.map (adjA.unit.app v) ≫ ψ.inv.app (A.obj v)
  let z : N ⟶ R.obj (p.obj N ⊗ w.obj (A.obj v)) :=
    adj.homEquiv _ _ ((ρ_ (p.obj N)).inv ≫ p.obj N ◁ i.hom)
  let u : p.obj N ⟶ K := (adj.homEquiv _ _).symm y ≫ K ◁ i.inv ≫ (ρ_ K).hom
  have hu : z ≫ R.map (u ▷ w.obj (A.obj v)) = y := by
    have h : ((ρ_ (p.obj N)).inv ≫ p.obj N ◁ i.hom) ≫ u ▷ w.obj (A.obj v) =
        (adj.homEquiv _ _).symm y := by
      rw [Category.assoc, whisker_exchange, ← rightUnitor_inv_naturality_assoc, Category.assoc,
        Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp, i.inv_hom_id, whiskerLeft_id,
        Category.comp_id]
    rw [← adj.homEquiv_naturality_right, h, Equiv.apply_symm_apply]
  refine ⟨u, fun F J x hx => ?_⟩
  let θ : N ≅ N ⊗ S.obj v := (ρ_ N).symm ≪≫ whiskerLeftIso N s.symm
  have hz (x : v ⟶ Γ.obj F) : θ.hom ≫ N ◁ S.map x ≫ toExterior e adjA adj N F =
      z ≫ R.map (p.obj N ◁ w.map ((adjA.homEquiv _ _).symm x)) := by
    rw [← adj.homEquiv_naturality_right, ← Equiv.symm_apply_eq, ← Category.assoc,
      adj.homEquiv_naturality_left_symm, homEquiv_symm_toExterior]
    have h₁ : e.hom.app v ≫ w.map (A.map x) = p.map (S.map x) ≫ e.hom.app _ :=
      (e.hom.naturality x).symm
    have h₂ : p.map (ρ_ N).inv ≫ δ p N (𝟙_ C) = (ρ_ _).inv ≫ p.obj N ◁ Functor.LaxMonoidal.ε p := by
      rw [Functor.Monoidal.map_rightUnitor_inv, Category.assoc, Category.assoc,
        Functor.Monoidal.μ_δ, Category.comp_id]
    rw [show θ.hom ≫ N ◁ S.map x = (ρ_ N).inv ≫ N ◁ (s.inv ≫ S.map x) by simp [θ], p.map_comp,
      Category.assoc, ← δ_natural_right_assoc, reassoc_of% h₂, adjA.homEquiv_counit]
    simp [i, ← whiskerLeft_comp, reassoc_of% h₁]
  have h : IsIso (toExterior e adjA adj N F ≫ R.map (u ▷ w.obj F) ≫ ψ.hom.app F) :=
    isIso_of_isColimit_cofan (G := S ⋙ tensorLeft N) (G' := H) hx θ fun j => by
      have h := hz (x j)
      have h' : R.map (K ◁ w.map ((adjA.homEquiv _ _).symm (x j))) ≫ ψ.hom.app F =
          ψ.hom.app (A.obj v) ≫ H.map (Γ.map ((adjA.homEquiv _ _).symm (x j))) :=
        ψ.hom.naturality _
      change θ.hom ≫ N ◁ S.map (x j) ≫ _ = _
      rw [reassoc_of% h, ← R.map_comp_assoc, whisker_exchange, R.map_comp, Category.assoc,
        reassoc_of% hu, h', Category.assoc, Iso.inv_hom_id_app_assoc, ← H.map_comp,
        ← adjA.homEquiv_unit, Equiv.apply_symm_apply]
  have := IsIso.of_isIso_comp_left (toExterior e adjA adj N F) (R.map (u ▷ w.obj F) ≫ ψ.hom.app F)
  exact IsIso.of_isIso_comp_right (R.map (u ▷ w.obj F)) (ψ.hom.app F)

end MainEquivalence

import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Associativity
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Associativity.UnitSlides

/-!
# The unit laws for the action at a puncture

The unit acts trivially on the value at a family of discs, by forgetting the marked disc and moving
the family back. With the slide this satisfies both unit laws at every family, and at no discs it is
the unit of the action on the distinguished object.

## Main definitions

* `Canon.MarkedInterval.JoinCoconeIso.unitIsoAt`: the unit acting on the value at a family.

## Main results

* `Canon.MarkedInterval.JoinCoconeIso.assocIso_unit_left`,
  `Canon.MarkedInterval.JoinCoconeIso.assocIso_unit_right`: the two unit laws.
-/

open CategoryTheory Limits MonoidalCategory Topology

noncomputable section

namespace Canon

universe w v u vE uE uS

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]

namespace DiscCocone

variable (σ : DiscCocone k A E o) {r : ℕ}

theorem unitAt_transport {e e' : DiscEmbeddings o (r + 1)} (p : Path e e') (X : Fin r → A) :
    (DiscValue.unitAt σ.unit e X).hom ≫ (σ.value.transport p (Fin.cons (𝟙_ A) X)).hom =
      (σ.value.transport (p.map (DiscConfiguration.drop r).precomp.continuous) X).hom ≫
        (DiscValue.unitAt σ.unit e' X).hom :=
  (congrArg Iso.hom (σ.transport_unit p _ (fun _ => rfl) X)).symm

theorem unitAt_cast_transport {e e' y : DiscEmbeddings o (r + 1)} (he : e = e') (q : Path e' y)
    (X : Fin r → A) {W : Fin (r + 1) → A} (hX : (Fin.cons (𝟙_ A) X : Fin (r + 1) → A) = W) :
    (DiscValue.unitAt σ.unit e X).hom ≫ (σ.value.cast he hX).hom ≫ (σ.value.transport q W).hom =
      (σ.value.transport ((q.map (DiscConfiguration.drop r).precomp.continuous).cast
          (congrArg _ he) rfl) X).hom ≫
        (DiscValue.unitAt σ.unit y X).hom ≫ (σ.value.cast rfl hX).hom := by
  subst he hX
  rw [Path.cast_rfl_rfl, ← reassoc_of% σ.unitAt_transport q X]
  simp [DiscValue.cast]

end DiscCocone

namespace MarkedInterval.JoinCoconeIso

section General

variable {I : MarkedInterval o} {σ : DiscCocone k A E o} {act : A ⥤ E ⥤ E}
  (T : JoinCoconeIso I σ act) {r : ℕ}

/-- The unit acts trivially on the value at a family of discs: the marked disc is forgotten and
the family moved back. -/
def unitIsoAt (e : DiscEmbeddings o r) (X : Fin r → A) :
    (act.obj (𝟙_ A)).obj (σ.value.obj e X) ≅ σ.value.obj e X :=
  T.comparisonAt e (𝟙_ A) X ≪≫ (DiscValue.unitAt σ.unit (I.join r e) X).symm ≪≫
    (σ.value.transport (I.pushPath e) X).symm

theorem unitIsoAt_inv (e : DiscEmbeddings o r) (X : Fin r → A) :
    (T.unitIsoAt e X).inv = (σ.value.transport (I.pushPath e) X).hom ≫
      (DiscValue.unitAt σ.unit (I.join r e) X).hom ≫ (T.comparisonAt e (𝟙_ A) X).inv := by
  simp [unitIsoAt]

/-- At no discs this is the unit of the action on the distinguished object. -/
theorem unitIsoAt_empty : T.unitIsoAt (DiscEmbeddings.empty o) Fin.elim0 = T.unitIso := by
  have hd : ∀ y : DiscEmbeddings o 0, y = DiscEmbeddings.empty o :=
    fun y => DiscEmbeddings.ext fun i => i.elim0
  have ht : (σ.value.transport (I.pushPath (DiscEmbeddings.empty o)) Fin.elim0).symm =
      σ.value.cast (hd _) rfl := by
    refine Iso.ext ((σ.value.transport_inv _ _).trans ?_)
    rw [show (I.pushPath (DiscEmbeddings.empty o)).symm =
      (Path.refl (DiscEmbeddings.empty o)).cast (hd _) rfl from
        Path.ext (funext fun t => hd _ |>.trans (hd _).symm), DiscValue.transport_cast,
      DiscValue.transport_refl]
    simp [DiscValue.cast]
  have key : ∀ (e₁ : DiscEmbeddings o 1) (h : I.join 0 (DiscEmbeddings.empty o) = e₁),
      T.unitIsoAt (DiscEmbeddings.empty o) Fin.elim0 =
        (T.comparisonAt _ (𝟙_ A) Fin.elim0 ≪≫ σ.value.cast h rfl) ≪≫
          (DiscValue.unitAt σ.unit e₁ Fin.elim0).symm ≪≫ σ.value.cast (hd _) rfl := by
    rintro _ rfl
    rw [unitIsoAt, ht]
    simp [DiscValue.cast]
  exact key I.disc (I.join_zero_discs _)

end General

variable [T2Space S] {d : DiscEmbeddings o 1}
  {σ : DiscCocone k A E (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
  {act : A ⥤ E ⥤ E} (T : JoinCoconeIso d.punctureInterval σ act) {r : ℕ}
  (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
  (a : A) (X : Fin r → A)

omit [Preadditive E] in
theorem unit_chain {P₀ P₁ P₂ P₃ P₄ P₅ P₆ Q₁ Q₂ : E} {f : P₀ ⟶ Q₁} {k₀ : Q₁ ⟶ P₁} {U : P₁ ⟶ P₂}
    {k : P₂ ⟶ P₃} {R : P₃ ⟶ P₄} {s : P₄ ⟶ P₅} {F : P₅ ⟶ P₆} {l : P₆ ⟶ P₀} {t : P₂ ⟶ P₅}
    {t' : P₁ ⟶ Q₂} {U' : Q₂ ⟶ P₅} {g : Q₂ ⟶ P₀} (hm : k ≫ R ≫ s = t) (hU : U ≫ t = t' ≫ U')
    (hu : U' ≫ F ≫ l = g) (hh : f ≫ k₀ ≫ t' ≫ g = 𝟙 _) :
    f ≫ k₀ ≫ U ≫ k ≫ R ≫ (s ≫ F) ≫ l = 𝟙 _ := by
  simp only [Category.assoc]
  rw [reassoc_of% hm, reassoc_of% hU, hu, hh]

omit [Preadditive E] in
theorem unit_comparison {P₀ P₁ P₂ P₃ Q₀ Q₁ Q₂ W : E} {p : P₀ ⟶ P₁} {u : P₁ ⟶ P₂} {c : P₂ ⟶ P₃}
    {c' : P₁ ⟶ Q₁} {k : Q₁ ⟶ Q₂} {i : P₀ ⟶ Q₀} {i' : Q₀ ⟶ P₀}
    {q : Q₀ ⟶ Q₁} {Q₃ : E} {s : P₃ ⟶ Q₃} {U' : Q₂ ⟶ W} {Z : E} {z : W ⟶ Z} {z' : Z ⟶ P₃}
    (hc : u ≫ c = c' ≫ k ≫ U' ≫ z ≫ z') (hp : p ≫ c' = i ≫ q) {s' : Q₃ ⟶ Q₀}
    (hh : q ≫ k ≫ U' ≫ z ≫ z' ≫ s ≫ s' = 𝟙 _) (hi : i ≫ i' = 𝟙 _) :
    p ≫ u ≫ c ≫ s ≫ s' ≫ i' = 𝟙 _ := by
  rw [reassoc_of% hc, reassoc_of% hp, reassoc_of% hh, hi]

/-- Forgetting the disc slid down below another and growing that one undoes the push. -/
theorem unit_slide_left :
    (σ.value.transport ((d.punctureInterval.pushPath e).map
        (d.punctureInterval.join r).continuous) (Fin.cons a X)).hom ≫
      (σ.value.cast (d.punctureInterval.join_drop (d.punctureInterval.join r e)) rfl).hom ≫
      (DiscValue.unitAt σ.unit _ (Fin.cons a X)).hom ≫
      (σ.value.cast rfl (X' := Fin.cons a (Fin.cons (𝟙_ A) X) ∘ swapFirst r)
        (DiscTuple.cons_swapFirst _ _ _)).hom ≫
      (DiscValue.relabelAt (σ.relabel (swapFirst r)) _ (Fin.cons a (Fin.cons (𝟙_ A) X))).hom ≫
      slide e (𝟙_ A) a X ≫
      (σ.value.mapIso (d.punctureInterval.join r e) (DiscTuple.consIso (λ_ a) X)).hom = 𝟙 _ := by
  have hm : (σ.value.cast rfl (X' := Fin.cons a (Fin.cons (𝟙_ A) X) ∘ swapFirst r)
        (DiscTuple.cons_swapFirst _ _ _)).hom ≫
      (DiscValue.relabelAt (σ.relabel (swapFirst r)) _ (Fin.cons a (Fin.cons (𝟙_ A) X))).hom ≫
      σ.carry (swapFirst r) (d.punctureInterval.motionAt e).symm
        (DiscTuple.cons_swapFirst (𝟙_ A) a X).symm =
      (σ.value.transport (d.punctureInterval.motionAt e).symm
        (Fin.cons (𝟙_ A) (Fin.cons a X))).hom :=
    (congrArg (_ ≫ ·) (σ.relabelAt_hom_carry _ _ _)).trans (σ.cast_transport_cast _ _ _)
  have hu := congrArg Iso.hom (σ.fuse_unit_left (d.punctureInterval.join r e) a X)
  simp only [Iso.trans_hom] at hu
  refine unit_chain hm (σ.unitAt_transport _ _) hu ?_
  rw [DiscValue.transportMotion]
  refine Eq.trans ?_ ((σ.value.transport_homotopic (d.homotopic_unit_left e) _).trans
    (σ.value.transport_refl _ _))
  rw [DiscValue.transport_trans, DiscValue.transport_trans, DiscValue.transport_cast]
  simp [DiscValue.cast]

theorem assocIso_unit_left :
    (act.obj a).map (T.unitIsoAt e X).inv ≫ (T.assocIso e (𝟙_ A) a X).hom ≫
      (act.map (λ_ a).hom).app _ = 𝟙 _ := by
  have hc := congrArg Iso.hom (T.comparison_unit (d.punctureInterval.join r e) a X)
  simp only [Iso.trans_hom, Functor.mapIso_hom] at hc
  have hp := T.comparisonAt_transport (d.punctureInterval.pushPath e) a X
  simp only [assocIso_hom, unitIsoAt_inv, Functor.map_comp, Category.assoc]
  rw [T.comparisonAt_consIso, Iso.map_inv_hom_id_assoc]
  exact unit_comparison hc hp (unit_slide_left (σ := σ) e a X) (Iso.hom_inv_id _)

omit [Preadditive E] in
theorem unit_chain' {P₀ P₁ P₂ P₃ P₄ Q₁ Q₂ Q₃ : E} {f : P₀ ⟶ P₁} {U : P₁ ⟶ P₂} {s : P₂ ⟶ P₃}
    {F : P₃ ⟶ P₄} {l : P₄ ⟶ P₀} {t : P₁ ⟶ Q₁} {U' : Q₁ ⟶ Q₂} {k : Q₂ ⟶ Q₃} {R : Q₃ ⟶ P₃}
    {g : Q₁ ⟶ P₀} (hU : U ≫ s = t ≫ U' ≫ k ≫ R) (hu : U' ≫ k ≫ R ≫ F ≫ l = g)
    (hh : f ≫ t ≫ g = 𝟙 _) : f ≫ U ≫ (s ≫ F) ≫ l = 𝟙 _ := by
  simp only [Category.assoc]
  rw [reassoc_of% hU, hu, hh]

/-- Forgetting the disc slid down over another and growing that one undoes the push. -/
theorem unit_slide_right :
    (σ.value.transport (d.punctureInterval.pushPath (d.punctureInterval.join r e))
        (Fin.cons a X)).hom ≫
      (DiscValue.unitAt σ.unit _ (Fin.cons a X)).hom ≫ slide e a (𝟙_ A) X ≫
      (σ.value.mapIso (d.punctureInterval.join r e) (DiscTuple.consIso (ρ_ a) X)).hom = 𝟙 _ := by
  have hm : (DiscValue.unitAt σ.unit _ (Fin.cons a X)).hom ≫
      σ.carry (swapFirst r) (d.punctureInterval.motionAt e).symm
        (DiscTuple.cons_swapFirst a (𝟙_ A) X).symm =
    (σ.value.transport (((d.punctureInterval.motionAt e).symm.map
        ((DiscConfiguration.drop (r + 1)).precomp.continuous.comp
          (DiscConfiguration.relabel (swapFirst r)).precomp.continuous)).cast
        (congrArg (DiscConfiguration.drop (r + 1)).precomp
          (d.relabel_swapFirst_relabel_swapFirst
            (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e))).symm) rfl) _).hom ≫
      (DiscValue.unitAt σ.unit _ (Fin.cons a X)).hom ≫
      (σ.value.cast rfl (X' := Fin.cons a (Fin.cons (𝟙_ A) X) ∘ swapFirst r)
        (DiscTuple.cons_swapFirst _ _ _)).hom ≫
      (DiscValue.relabelAt (σ.relabel (swapFirst r)) _ (Fin.cons a (Fin.cons (𝟙_ A) X))).hom := by
    refine (congrArg (_ ≫ ·) (σ.carry_eq_transport_relabelAt
      (DiscEmbeddings.swapFirst_mul_swapFirst r) _ (DiscTuple.cons_swapFirst a (𝟙_ A) X).symm
      (d.relabel_swapFirst_relabel_swapFirst _).symm (DiscTuple.cons_swapFirst _ _ _))).trans ?_
    exact comp₃ (σ.unitAt_cast_transport _ _ _ _)
  have hu := congrArg Iso.hom (σ.fuse_unit_right (d.punctureInterval.join r e) a X)
  simp only [Iso.trans_hom] at hu
  refine unit_chain' hm hu ?_
  rw [DiscValue.transportMotion]
  refine Eq.trans ?_ ((σ.value.transport_homotopic (d.homotopic_unit_right e) _).trans
    (σ.value.transport_refl _ _))
  rw [DiscValue.transport_trans, DiscValue.transport_trans]

theorem assocIso_unit_right :
    (T.comparisonAt e a X).hom ≫
      (T.unitIsoAt (d.punctureInterval.join r e) (Fin.cons a X)).inv ≫
      (act.obj (𝟙_ A)).map (T.comparisonAt e a X).inv ≫ (T.assocIso e a (𝟙_ A) X).hom ≫
      (act.map (ρ_ a).hom).app _ = 𝟙 _ := by
  simp only [assocIso_hom, unitIsoAt_inv, Category.assoc]
  rw [T.comparisonAt_consIso, Iso.map_inv_hom_id_assoc, Iso.inv_hom_id_assoc,
    reassoc_of% unit_slide_right (σ := σ) e a X, Iso.hom_inv_id]

end MarkedInterval.JoinCoconeIso

end Canon

end

import Canon.Lemmas.MainEquivalence.Covectors.CommonExtension
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.LiftedPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartCover

/-!
# Points whose images lift

Let maps of points of a prestack be families of maps of their images in finitely many prestacks.  If
lifts of the images of a point along a morphism come from one point, the points over fields lift
when all their images do so after extensions.

## Main results

* `MainEquivalence.exists_common_hom`: common extensions of finitely many points over fields.
* `MainEquivalence.exists_obj_mem_pointsOff`: an image of a point that does not lift does not lift.
-/

universe u

open CategoryTheory DerivedGeometry SatakeTheory

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- **Common extensions** of finitely many points over one point with values in fields. -/
theorem exists_common_hom {P : ClassicalPrestack k} {ι : Type*} [Finite ι] {x : P.obj}
    (hx : IsField (P.p.obj x)) {a : ι → P.obj} (ha : ∀ i, IsField (P.p.obj (a i)))
    (f : ∀ i, Nonempty (x ⟶ a i)) :
    ∃ z, IsField (P.p.obj z) ∧ Nonempty (x ⟶ z) ∧ ∀ i, Nonempty (a i ⟶ z) := by
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ z, IsField (P.p.obj z) ∧ Nonempty (x ⟶ z) ∧
      ∀ i ∈ s, Nonempty (a i ⟶ z) by
    obtain ⟨z, hz, g, h⟩ := this Finset.univ
    exact ⟨z, hz, g, fun i => h i (Finset.mem_univ i)⟩
  classical
  refine fun s => s.induction_on ⟨x, hx, ⟨𝟙 x⟩, fun i hi => absurd hi (Finset.notMem_empty i)⟩ ?_
  rintro i s - ⟨z, hz, ⟨g⟩, h⟩
  have := hz.nontrivial
  have := (ha i).nontrivial
  obtain ⟨w, m, n, hw, -⟩ := ClassicalPrestack.exists_common_isField hx g (f i).some
  refine ⟨w, hw, ⟨g ≫ m⟩, fun j hj => ?_⟩
  obtain rfl | hj := Finset.mem_insert.1 hj
  · exact ⟨n⟩
  · exact (h j hj).map (· ≫ m)

section Lifts

variable {Q P : ClassicalPrestack k} {T : Q.toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- Points with a map from the image of a point are images of extensions of the point, up to a map
that fixes the algebra. -/
theorem exists_hom_obj {a : Q.obj} {y : P.obj} (m : T.obj a ⟶ y) :
    ∃ (b : Q.obj) (_ : a ⟶ b) (e : P.p.obj y = P.p.obj (T.obj b)) (g : y ⟶ T.obj b),
      P.p.map g = eqToHom e := by
  obtain ⟨⟨C, _, p⟩, hl, hc⟩ := Q
  obtain ⟨T, hT⟩ := T
  change C ⥤ P.obj at T
  change T ⋙ P.p = p at hT
  subst hT
  obtain ⟨b, f, hf⟩ := hl a (P.p.map m)
  have e : P.p.obj (T.obj b) = P.p.obj y := IsHomLift.codomain_eq (T ⋙ P.p) (P.p.map m) f
  obtain ⟨g, ⟨hg, -⟩, -⟩ := P.existsUnique_factor m (T.map f) (eqToHom e.symm)
    ((IsHomLift.fac' (T ⋙ P.p) (P.p.map m) f).trans (Category.id_comp _)).symm
  exact ⟨b, f, e.symm, g, hg⟩

end Lifts

private theorem exists_map_comp {P : ClassicalPrestack k} {a b c : P.obj} {m : a ⟶ b} {n : b ⟶ c}
    (hm : ∃ e, P.p.map m = eqToHom e) (hn : ∃ e, P.p.map n = eqToHom e) :
    ∃ e, P.p.map (m ≫ n) = eqToHom e := by
  obtain ⟨e, hm⟩ := hm
  obtain ⟨e', hn⟩ := hn
  exact ⟨e.trans e', by rw [Functor.map_comp, hm, hn, eqToHom_trans]⟩

/-- **Points over fields lift when their images do**, if maps are families of maps of the images and
lifts of the images come from one point. -/
theorem exists_obj_mem_pointsOff {ι : Type*} [Finite ι] {Q₁ Q₂ : ClassicalPrestack k}
    {P₁ P₂ : ι → ClassicalPrestack k} {Φ : Q₁.toBasedCategory ⥤ᵇ Q₂.toBasedCategory}
    {Ψ : ∀ i, (P₁ i).toBasedCategory ⥤ᵇ (P₂ i).toBasedCategory}
    {T₁ : ∀ i, Q₁.toBasedCategory ⥤ᵇ (P₁ i).toBasedCategory}
    {T₂ : ∀ i, Q₂.toBasedCategory ⥤ᵇ (P₂ i).toBasedCategory} (hT : IsJoint T₂)
    (hs : ∀ i b, ∃ s : (Ψ i).obj ((T₁ i).obj b) ⟶ (T₂ i).obj (Φ.obj b),
      ∃ e, (P₂ i).p.map s = eqToHom e)
    (hglue : ∀ (a : Q₂.obj) (c : ∀ i, (P₁ i).obj),
      (∀ i, ∃ m : (T₂ i).obj a ⟶ (Ψ i).obj (c i), ∃ e, (P₂ i).p.map m = eqToHom e) →
        ∃ b, Q₂.p.obj a = Q₁.p.obj b ∧
          ∀ i, ∃ g : c i ⟶ (T₁ i).obj b, ∃ e, (P₁ i).p.map g = eqToHom e)
    {a : Q₂.obj} (ha : IsField (Q₂.p.obj a)) (h : a ∈ pointsOff Φ) :
    ∃ i, (T₂ i).obj a ∈ pointsOff (Ψ i) := by
  by_contra! hc
  simp only [pointsOff, Set.mem_ofPred_eq, not_forall, not_isEmpty_iff] at hc
  choose c hc m using hc
  choose b f e g hg using fun i => exists_hom_obj (m i).some
  have hb (i) : IsField (Q₂.p.obj (b i)) :=
    (((T₂ i).w_obj _).symm.trans ((e i).symm.trans ((Ψ i).w_obj _))) ▸ hc i
  obtain ⟨z, hz, ⟨f₀⟩, n⟩ := exists_common_hom ha hb fun i => ⟨f i⟩
  choose d l hl using fun i => exists_hom_of_obj_hom (F := Ψ i) (g i ≫ (T₂ i).map (n i).some)
  obtain ⟨y, hy, q⟩ := hglue z d fun i => ⟨l i, hl i⟩
  choose q hq using q
  choose s hs using hs
  have ht (i) : ∃ e, (P₂ i).p.map (l i ≫ (Ψ i).map (q i) ≫ s i y) = eqToHom e :=
    exists_map_comp (hl i) (exists_map_comp ⟨_, map_p_map_of_eq (Ψ i) (hq i).choose_spec⟩ (hs i y))
  obtain ⟨w, -, -⟩ := hT (a := z) (b := Φ.obj y) (eqToHom (hy.trans (Φ.w_obj y).symm)) _ fun i =>
    (ht i).choose_spec.trans (by simp [imageMap])
  exact (h y (hy ▸ hz)).false (f₀ ≫ w)

end MainEquivalence

end

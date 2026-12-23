import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.SSet.LoopSpacesDiscrete
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Subtraction up to homotopy

On a Kan complex with a subtraction up to homotopy, two maps from the boundary of a simplex that
are homotopic and agree on the first horn are homotopic relative to this horn: their differences
with the first map are null homotopic, so they extend over the simplex, where the horn inclusion is
anodyne.

## Main definitions and results

* `SSet.HasSubtraction`: subtractions up to homotopy.
* `SSet.HasSubtraction.of_isWeakEquivalence`, `SSet.HasSubtraction.ulift`: transport.
* `SSet.exists_homotopy_rel_face`: the relative homotopy, on the first face.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace SSet

/-- A simplicial set *has a subtraction* if, up to homotopy, `x - x` is constant and `y` can be
recovered from `x` and `y - x`. -/
def HasSubtraction (B : SSet.{u}) : Prop :=
  ∃ (z : B _⦋0⦌) (s a : B ⊗ B ⟶ B),
    HomotopyClass.mk (lift (𝟙 B) (𝟙 B) ≫ s) = HomotopyClass.mk (const z) ∧
      HomotopyClass.mk (lift (fst B B) s ≫ a) = HomotopyClass.mk (snd B B)

variable {B X Y : SSet.{u}}

/-- Pairs with homotopic second entries are homotopic. -/
theorem mk_lift_congr [KanComplex B] (f : X ⟶ Y) {g g' : X ⟶ B}
    (h : HomotopyClass.mk g = HomotopyClass.mk g') :
    HomotopyClass.mk (lift f g) = HomotopyClass.mk (lift f g') := by
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq h
  exact HomotopyClass.mk_eq_of_homotopy
    { h := lift (fst _ _ ≫ f) H.h
      h₀ := by rw [comp_lift, H.h₀, ι₀_fst_assoc]; rfl
      h₁ := by rw [comp_lift, H.h₁, ι₁_fst_assoc]; rfl
      rel := by ext _ ⟨⟨_, hx⟩, _⟩ <;> exact hx.elim }

/-- Subtractions are carried along homotopy equivalences. -/
theorem HasSubtraction.of_isWeakEquivalence [KanComplex X] [KanComplex B] (h : HasSubtraction B)
    {f : X ⟶ B} (hf : HigherCat.IsWeakEquivalence f) : HasSubtraction X := by
  obtain ⟨z, s, a, hs, ha⟩ := h
  obtain ⟨g, hfg, hgf⟩ := hf.exists_homotopyInverse
  refine ⟨g.app _ z, (f ⊗ₘ f) ≫ s ≫ g, (f ⊗ₘ f) ≫ a ≫ g, ?_, ?_⟩
  · have e := HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_comp_congr_right f hs) g
    rw [comp_const, const_comp] at e
    refine Eq.trans (congrArg HomotopyClass.mk ?_) e
    simp [comp_lift_assoc]
  · have e := HomotopyClass.mk_comp_congr_left (mk_lift_congr ((f ⊗ₘ f) ≫ fst B B)
      (HomotopyClass.mk_comp_congr_right ((f ⊗ₘ f) ≫ s) hgf)) (a ≫ g)
    have e' := HomotopyClass.mk_comp_congr_right (f ⊗ₘ f)
      (HomotopyClass.mk_comp_congr_left ha g)
    have e'' := HomotopyClass.mk_comp_congr_right (snd X X) hfg
    refine Eq.trans (congrArg HomotopyClass.mk ?_) (e.trans (Eq.trans (congrArg HomotopyClass.mk ?_)
      (e'.trans (Eq.trans (congrArg HomotopyClass.mk ?_) e''))))
    · simp
    · simp [comp_lift_assoc]
    · simp

/-- Subtractions lift to a larger universe. -/
theorem HasSubtraction.ulift (h : HasSubtraction B) :
    HasSubtraction (uliftFunctor.{v}.obj B) := by
  obtain ⟨z, s, a, hs, ha⟩ := h
  refine ⟨⟨z⟩, (Ulift.tensorIso B B).inv ≫ uliftFunctor.{v}.map s,
    (Ulift.tensorIso B B).inv ≫ uliftFunctor.{v}.map a, HomotopyClass.mk_eq_mk_iff.2 ?_,
    HomotopyClass.mk_eq_mk_iff.2 ?_⟩
  · exact (Ulift.eqvGen_homotopy_map_iff.{v} _ _).2 (HomotopyClass.mk_eq_mk_iff.1 hs)
  · have e := HomotopyClass.mk_comp_congr_right (Ulift.tensorIso.{v} B B).inv
      (HomotopyClass.mk_eq_mk_iff.2
        ((Ulift.eqvGen_homotopy_map_iff.{v} _ _).2 (HomotopyClass.mk_eq_mk_iff.1 ha)))
    exact HomotopyClass.mk_eq_mk_iff.1 e


section relEnds

open HomSpaceKan

variable {Z : SSet.{u}} (A : Z.Subcomplex)

/-- Two maps that agree on `A`, as the ends of a cylinder that is constant over `A`. -/
def relEnds (f g : Z ⟶ B) (h : A.ι ≫ f = A.ι ≫ g) :
    (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ B where
  app m := ↾fun w => if stdSimplex.asOrderHom w.1.2 0 = 0 then f.app m w.1.1 else g.app m w.1.1
  naturality m m' θ := by
    ext ⟨⟨z, t⟩, hw⟩
    change (if stdSimplex.asOrderHom t (θ.unop.toOrderHom 0) = 0 then f.app m' (Z.map θ z)
      else g.app m' (Z.map θ z)) =
        B.map θ (if stdSimplex.asOrderHom t 0 = 0 then f.app m z else g.app m z)
    rw [apply_ite (B.map θ), ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    rcases (Subcomplex.mem_unionProd_iff A _ _).1 hw with ht | hz
    · obtain ⟨i, hi⟩ := exists_boundary_eq ⟨t, ht⟩
      rw [hi, hi]
    · have e : f.app m' (Z.map θ z) = g.app m' (Z.map θ z) :=
        congrArg (fun φ => φ.app m' ⟨_, A.map θ hz⟩) h
      rw [e, ite_self, ite_self]

variable {A} {f g : Z ⟶ B} (h : A.ι ≫ f = A.ι ≫ g)

/-- The value of `relEnds` on a simplex of the cylinder. -/
theorem relEnds_apply {Φ : Z ⊗ Δ[1] ⟶ B}
    (hΦ : (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι ≫ Φ = relEnds A f g h)
    {m : SimplexCategoryᵒᵖ} (z : Z.obj m) (t : (Δ[1] : SSet.{u}).obj m)
    (hz : t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m ∨ z ∈ A.obj m) :
    Φ.app m (z, t) = if stdSimplex.asOrderHom t 0 = 0 then f.app m z else g.app m z :=
  congrArg (fun φ => φ.app m ⟨(z, t), (Subcomplex.mem_unionProd_iff A _ _).2 hz⟩) hΦ

/-- A cylinder that extends `relEnds` is a homotopy relative to `A`. -/
theorem ends_of_relEnds {Φ : Z ⊗ Δ[1] ⟶ B}
    (hΦ : (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι ≫ Φ = relEnds A f g h) :
    ι₀ ≫ Φ = f ∧ ι₁ ≫ Φ = g ∧ A.ι ▷ Δ[1] ≫ Φ = fst _ _ ≫ A.ι ≫ f := by
  refine ⟨?_, ?_, ?_⟩
  · ext m z
    exact (relEnds_apply h hΦ z _ (Or.inl (not_surjective_const 0))).trans (if_pos rfl)
  · ext m z
    exact (relEnds_apply h hΦ z _ (Or.inl (not_surjective_const 1))).trans (if_neg one_ne_zero)
  · ext m ⟨z, t⟩
    refine (relEnds_apply h hΦ z.1 t (Or.inr z.2)).trans ?_
    have e : f.app m z.1 = g.app m z.1 := congrArg (fun φ => φ.app m z) h
    exact (congrArg (ite _ _) e.symm).trans (ite_self _)

/-- `relEnds` follows maps of the target. -/
theorem relEnds_comp {B' : SSet.{u}} (k : B ⟶ B') :
    relEnds A f g h ≫ k = relEnds A (f ≫ k) (g ≫ k) (by rw [reassoc_of% h]) := by
  ext d x
  exact apply_ite (k.app d) _ _ _

/-- A homotopy relative to `A` restricts to `relEnds`. -/
theorem ι_comp_eq_relEnds {Φ : Z ⊗ Δ[1] ⟶ B} (h₀ : ι₀ ≫ Φ = f) (h₁ : ι₁ ≫ Φ = g)
    (hA : A.ι ▷ Δ[1] ≫ Φ = fst _ _ ≫ A.ι ≫ f) :
    (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι ≫ Φ = relEnds A f g h := by
  ext d ⟨⟨z, t⟩, hw⟩
  change Φ.app d (z, t) = if stdSimplex.asOrderHom t 0 = 0 then f.app d z else g.app d z
  rcases (Subcomplex.mem_unionProd_iff A _ _).1 hw with ht | hz
  · obtain ⟨i, hi⟩ := exists_boundary_eq ⟨t, ht⟩
    have e := congrArg (fun t => Φ.app d (z, t)) (eq_const_app t i hi z)
    fin_cases i
    · exact e.trans ((congrArg (fun φ => φ.app d z) h₀).trans (if_pos (hi 0)).symm)
    · exact e.trans ((congrArg (fun φ => φ.app d z) h₁).trans
        (if_neg fun h => absurd ((hi 0).symm.trans h) (by decide)).symm)
  · have e : f.app d z = g.app d z := congrArg (fun φ => φ.app d ⟨z, hz⟩) h
    refine (congrArg (fun φ => φ.app d (⟨z, hz⟩, t)) hA).trans ?_
    change f.app d z = _
    split_ifs
    exacts [rfl, e]

/-- **Subtraction makes homotopies relative.** -/
theorem exists_homotopy_rel_face [KanComplex B] (hB : HasSubtraction B) {m : ℕ}
    {p q : (∂Δ[m + 1] : SSet.{u}) ⟶ B} (hpq : HomotopyClass.mk p = HomotopyClass.mk q)
    (h : ∀ (d : SimplexCategoryᵒᵖ) (x : (∂Δ[m + 1] : SSet.{u}).obj d),
      x.1 ∈ (Λ[m + 1, 0] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d → p.app d x = q.app d x) :
    ∃ Φ : Δ[m] ⊗ Δ[1] ⟶ B, ι₀ ≫ Φ = boundary.ι 0 ≫ p ∧ ι₁ ≫ Φ = boundary.ι 0 ≫ q ∧
      (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ Φ =
        fst _ _ ≫ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ boundary.ι 0 ≫ p := by
  obtain ⟨z, s, a, hs, ha⟩ := hB
  let Λ : (Δ[m + 1] : SSet.{u}).Subcomplex := Λ[m + 1, 0]
  let D : (Δ[m + 1] : SSet.{u}).Subcomplex := ∂Δ[m + 1]
  let C : (Δ[m] : SSet.{u}).Subcomplex := ∂Δ[m]
  -- the differences extend over the simplex
  have hs₀ : HomotopyClass.mk (lift p p ≫ s) = HomotopyClass.mk (const z) := by
    have e := HomotopyClass.mk_comp_congr_right p hs
    rwa [comp_const, ← Category.assoc, comp_lift, Category.comp_id] at e
  have hs₁ : HomotopyClass.mk (lift p q ≫ s) = HomotopyClass.mk (const z) :=
    (HomotopyClass.mk_comp_congr_left (mk_lift_congr p hpq.symm) s).trans hs₀
  obtain ⟨F₀, hF₀⟩ := (exists_extension_iff_of_eqvGen_homotopy D.ι
    (HomotopyClass.mk_eq_mk_iff.1 hs₀)).2 ⟨const z, comp_const _ _⟩
  obtain ⟨F₁, hF₁⟩ := (exists_extension_iff_of_eqvGen_homotopy D.ι
    (HomotopyClass.mk_eq_mk_iff.1 hs₁)).2 ⟨const z, comp_const _ _⟩
  have e₀ : ∀ {d : SimplexCategoryᵒᵖ} (x : (∂Δ[m + 1] : SSet.{u}).obj d),
      F₀.app d x.1 = s.app d (p.app d x, p.app d x) := fun {d} x =>
    congrArg (fun φ => φ.app d x) hF₀
  have e₁ : ∀ {d : SimplexCategoryᵒᵖ} (x : (∂Δ[m + 1] : SSet.{u}).obj d),
      F₁.app d x.1 = s.app d (p.app d x, q.app d x) := fun {d} x =>
    congrArg (fun φ => φ.app d x) hF₁
  have hle : Λ ≤ D := fun d x hx hs => hx (Set.eq_univ_iff_forall.2 fun j => Or.inl (hs j))
  have hΛ : Λ.ι ≫ F₀ = Λ.ι ≫ F₁ := by
    ext d x
    refine (e₀ ⟨x.1, hle _ x.2⟩).trans (Eq.trans ?_ (e₁ ⟨x.1, hle _ x.2⟩).symm)
    rw [h d ⟨x.1, hle _ x.2⟩ x.2]
  -- hence they are homotopic relative to the horn
  obtain ⟨Φ, hΦ⟩ := exists_extension_of_anodyneExtensions
    (anodyneExtensions_unionProd_ι' Λ (∂Δ[1]) (anodyneExtensions.horn_ι 0)) (relEnds Λ F₀ F₁ hΛ)
  let p' : Δ[m] ⟶ B := boundary.ι 0 ≫ p
  let q' : Δ[m] ⟶ B := boundary.ι 0 ≫ q
  have h' : C.ι ≫ p' = C.ι ≫ q' := by
    ext d x
    exact h d _ (δ_zero_mem_horn x)
  let W := C.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hW : W.ι ≫ stdSimplex.δ 0 ▷ Δ[1] ≫ Φ =
      lift (W.ι ≫ fst _ _ ≫ p') (relEnds C p' q' h') ≫ s := by
    ext d ⟨⟨x, t⟩, hw⟩
    refine (relEnds_apply hΛ hΦ _ t (((Subcomplex.mem_unionProd_iff C _ _).1 hw).imp_right
      fun hx => δ_zero_mem_horn ⟨x, hx⟩)).trans ?_
    by_cases ht : stdSimplex.asOrderHom t 0 = 0
    · exact (if_pos ht).trans ((e₀ ((boundary.ι (0 : Fin (m + 2))).app d x)).trans
        (congrArg (s.app d) (Prod.ext rfl (if_pos ht).symm)))
    · exact (if_neg ht).trans ((e₁ ((boundary.ι (0 : Fin (m + 2))).app d x)).trans
        (congrArg (s.app d) (Prod.ext rfl (if_neg ht).symm)))
  -- adding the first map again recovers the maps
  have key := HomotopyClass.mk_comp_congr_right (lift (W.ι ≫ fst _ _ ≫ p') (relEnds C p' q' h')) ha
  rw [lift_snd, ← Category.assoc, comp_lift, lift_fst, ← hW] at key
  obtain ⟨Ψ, hΨ⟩ := (exists_extension_iff_of_eqvGen_homotopy W.ι
    (HomotopyClass.mk_eq_mk_iff.1 key)).1 ⟨lift (fst _ _ ≫ p') (stdSimplex.δ 0 ▷ Δ[1] ≫ Φ) ≫ a, by
      rw [← Category.assoc, comp_lift]⟩
  exact ⟨Ψ, ends_of_relEnds h' hΨ⟩

end relEnds

end SSet

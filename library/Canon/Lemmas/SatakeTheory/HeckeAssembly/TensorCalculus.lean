import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorFamilies

/-!
# Calculus of pointwise tensor products

Pointwise tensor products of functors are unique up to natural equivalence, restrict along maps of
the parameters and are kept by symmetric monoidal functors.

## Main results

* `SatakeTheory.IsPointwiseTensorOf.map`, `SatakeTheory.IsPointwiseTensorOf.comp_left`,
  `SatakeTheory.IsPointwiseTensorOf.areNaturallyEquivalent`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

variable {E E' K K' : SSet.{u}} {n : ℕ}

/-- The image of a family of coCartesian edges under a map that keeps them. -/
theorem isCoCartesianTransformation_comp {B : SSet.{u}} {p : E ⟶ B} {q : E' ⟶ B} {F : E ⟶ E'}
    (hF : F ≫ q = p) (hF' : ∀ e : E _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e))
    {f : B _⦋1⦌} {h : K ⊗ Δ[1] ⟶ E} (hh : IsCoCartesianTransformation p f h) :
    IsCoCartesianTransformation q f (h ≫ F) := by
  refine ⟨by rw [Category.assoc, hF, hh.1], fun k => ?_⟩
  rw [← Category.assoc, yonedaEquiv_comp]
  exact hF' _ (hh.2 k)

/-- A family of coCartesian edges restricts along maps of the parameters. -/
theorem isCoCartesianTransformation_comp_left {B : SSet.{u}} {p : E ⟶ B} {f : B _⦋1⦌}
    {h : K ⊗ Δ[1] ⟶ E} (hh : IsCoCartesianTransformation p f h) (k : K' ⟶ K) :
    IsCoCartesianTransformation p f (k ▷ Δ[1] ≫ h) := by
  refine ⟨by rw [Category.assoc, hh.1, whiskerRight_snd_assoc], fun v => ?_⟩
  rw [lift_whiskerRight_assoc, const_comp]
  exact hh.2 _

/-- **Symmetric monoidal functors keep pointwise tensor products.** -/
theorem _root_.InfinityCat.IsPointwiseTensorOf.map {p : E ⟶ NFin.{u}} {q : E' ⟶ NFin.{u}}
    {F : E ⟶ E'} (hF : IsSymMonFunctor p q F) {a : Fin n → (K ⟶ (underlying p : SSet.{u}))}
    {x : K ⟶ E} {r : Fin n → (K ⊗ Δ[1] ⟶ E)} {b : K ⟶ (underlying p : SSet.{u})}
    {t : K ⊗ Δ[1] ⟶ E} (h : IsPointwiseTensorOf p a x r b t)
    {a' : Fin n → (K ⟶ (underlying q : SSet.{u}))} {b' : K ⟶ (underlying q : SSet.{u})}
    (ha : ∀ i, a' i ≫ (underlying q).ι = a i ≫ (underlying p).ι ≫ F)
    (hb : b' ≫ (underlying q).ι = b ≫ (underlying p).ι ≫ F) :
    IsPointwiseTensorOf q a' (x ≫ F) (fun i => r i ≫ F) b' (t ≫ F) := by
  obtain ⟨hx, ht, hc⟩ := h
  exact ⟨⟨by rw [Category.assoc, hF.1, hx.over], fun i => by rw [← Category.assoc, hx.ι₀_proj],
      fun i => by rw [← Category.assoc, hx.ι₁_proj, ha, Category.assoc],
      fun i => isCoCartesianTransformation_comp hF.1 hF.2 (hx.isCoCartesian i)⟩,
    ⟨by rw [← Category.assoc, ht.ι₀_eq], by rw [← Category.assoc, ht.ι₁_eq, hb, Category.assoc],
      by rw [Category.assoc, hF.1, ht.over]⟩, isCoCartesianTransformation_comp hF.1 hF.2 hc⟩

variable {q : E ⟶ NFin.{u}} {a : Fin n → (K ⟶ (underlying q : SSet.{u}))} {x : K ⟶ E}
  {r : Fin n → (K ⊗ Δ[1] ⟶ E)} {b : K ⟶ (underlying q : SSet.{u})} {t : K ⊗ Δ[1] ⟶ E}

/-- **Pointwise tensor products restrict** along maps of the parameters. -/
theorem _root_.InfinityCat.IsPointwiseTensorOf.comp_left (h : IsPointwiseTensorOf q a x r b t)
    (k : K' ⟶ K) : IsPointwiseTensorOf q (fun i => k ≫ a i) (k ≫ x) (fun i => k ▷ Δ[1] ≫ r i)
      (k ≫ b) (k ▷ Δ[1] ≫ t) := by
  obtain ⟨hx, ht, hc⟩ := h
  exact ⟨⟨by rw [Category.assoc, hx.over, comp_const], fun i => by rw [ι₀_comp_assoc, hx.ι₀_proj],
      fun i => by rw [ι₁_comp_assoc, hx.ι₁_proj, Category.assoc],
      fun i => isCoCartesianTransformation_comp_left (hx.isCoCartesian i) k⟩,
    ⟨by rw [ι₀_comp_assoc, ht.ι₀_eq], by rw [ι₁_comp_assoc, ht.ι₁_eq, Category.assoc],
      by rw [Category.assoc, ht.over, whiskerRight_snd_assoc]⟩,
    isCoCartesianTransformation_comp_left hc k⟩

/-- A tuple as a family in the fibre, with its projections as transports. -/
theorem exists_isTransport_of_isTupleOf (h : IsTupleOf q a x r) :
    ∃ y : K ⟶ (fibre q (NFin.pt n) : SSet.{u}), y ≫ (fibre q (NFin.pt n)).ι = x ∧
      ∀ i, IsTransport q (NFin.rho n i) y (a i) (r i) := by
  refine ⟨Subcomplex.lift x (range_le_fibre q _ x h.over), Subcomplex.lift_ι _ _, fun i =>
    ⟨h.isCoCartesian i, ?_, h.ι₁_proj i⟩⟩
  rw [Subcomplex.lift_ι, h.ι₀_proj]

/-- **Tuples are unique** up to natural equivalence. -/
theorem areNaturallyEquivalent_of_transports [hq : IsSymmetricMonoidal q]
    {y y' : K ⟶ (fibre q (NFin.pt n) : SSet.{u})}
    (h : ∀ i, IsTransport q (NFin.rho n i) y (a i) (r i))
    {a' : Fin n → (K ⟶ (underlying q : SSet.{u}))} {r' : Fin n → (K ⊗ Δ[1] ⟶ E)}
    (h' : ∀ i, IsTransport q (NFin.rho n i) y' (a' i) (r' i))
    (ha : ∀ i, AreNaturallyEquivalent (a i) (a' i)) : AreNaturallyEquivalent y y' := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory E := quasicategory_of_innerFibration q
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre q (NFin.pt n) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨F, hF, -, hY, G, h₁, -⟩ := hq.segal n
  have key : ∀ {z : K ⟶ (fibre q (NFin.pt n) : SSet.{u})}
      {b : Fin n → (K ⟶ (underlying q : SSet.{u}))} {s : Fin n → (K ⊗ Δ[1] ⟶ E)},
      (∀ i, IsTransport q (NFin.rho n i) z (b i) (s i)) →
        AreNaturallyEquivalent (z ≫ Pi.lift F) (Pi.lift b) := by
    intro z b s hz
    rw [show z ≫ Pi.lift F = Pi.lift fun i => z ≫ F i from
      Pi.hom_ext _ _ fun i => by simp]
    refine AreNaturallyEquivalent.pi_lift fun i => ?_
    obtain ⟨t, ht, t₀, t₁⟩ := hF i
    refine IsTransport.areNaturallyEquivalent hq.isCoCartesianFibration (h := z ▷ Δ[1] ≫ t)
      ⟨isCoCartesianTransformation_comp_left ht z, ?_, ?_⟩ (hz i)
    · rw [ι₀_comp_assoc, t₀]
    · rw [ι₁_comp_assoc, t₁, Category.assoc]
  have e := ((key h).trans (AreNaturallyEquivalent.pi_lift ha)).trans (key h').symm
  have e' := (h₁.comp_left y).trans ((e.comp_right G).trans (h₁.comp_left y').symm)
  simpa using e'

/-- **Pointwise tensor products are unique** up to natural equivalence. -/
theorem _root_.InfinityCat.IsPointwiseTensorOf.areNaturallyEquivalent [hq : IsSymmetricMonoidal q]
    (h : IsPointwiseTensorOf q a x r b t) {a' : Fin n → (K ⟶ (underlying q : SSet.{u}))}
    {x' : K ⟶ E} {r' : Fin n → (K ⊗ Δ[1] ⟶ E)} {b' : K ⟶ (underlying q : SSet.{u})}
    {t' : K ⊗ Δ[1] ⟶ E} (h' : IsPointwiseTensorOf q a' x' r' b' t')
    (ha : ∀ i, AreNaturallyEquivalent (a i) (a' i)) : AreNaturallyEquivalent b b' := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨y, rfl, hy⟩ := exists_isTransport_of_isTupleOf h.1
  obtain ⟨y', rfl, hy'⟩ := exists_isTransport_of_isTupleOf h'.1
  have ht : IsTransport q (NFin.fold n) y b t := ⟨h.2.2, h.2.1.ι₀_eq, h.2.1.ι₁_eq⟩
  have ht' : IsTransport q (NFin.fold n) y' b' t' := ⟨h'.2.2, h'.2.1.ι₀_eq, h'.2.1.ι₁_eq⟩
  obtain ⟨s, hs⟩ := ht'.exists_of_source hq.isCoCartesianFibration.1
    (areNaturallyEquivalent_of_transports hy hy' ha)
  exact ht.areNaturallyEquivalent hq.isCoCartesianFibration hs

end SatakeTheory

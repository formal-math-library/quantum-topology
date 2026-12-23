/-
Values of orientations at bases that correspond under a Mayer–Vietoris sequence.
-/
import Canon.Lemmas.RefinedNotions.DeterminantSequence.MayerVietoris

/-!
# Orientations and the Mayer–Vietoris sequence

## Main statements

* `RefinedNotions.DeterminantSequence.toPair_mul_toPair`: the values of orientations of a space that
  consists of two pieces, of the pieces and of their common part.
-/

open AlgebraicTopology DetCohomology Function Module Set StatementNotions StatementNotions.OpenModuli
open Topology

universe u

noncomputable section

namespace RefinedNotions.DeterminantSequence

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z] {A : Set S}
  {B : Set T} {C : Set Z} {f : C(S, Z)} {g : C(T, Z)} {k : C(A, T)}

/-- The orientations of the complex of functions on points and paths of a pair. -/
abbrev Orient (A : Set S) : Type u := OpenModuli.Orientation (relCoboundary A)

/-- The connecting homomorphism of a pair in terms of functions on points and paths. -/
theorem exists_connecting_part (y : relativeCohomology ℤ A ℤ ∅ 0) :
    ∃ m n, (relRestrict ((ContinuousMap.id S).restrict A) (mapsTo_empty _ ∅)).φ₀ m =
        (relH0Equiv ∅ y).1 ∧
      relCoboundary ∅ m = (relRestrict (.id S) (mapsTo_empty (ContinuousMap.id S) A)).φ₁ n ∧
        (LinearMap.range (relCoboundary A)).mkQ n =
          relH1Equiv A (relativeCohomology.connecting ℤ ℤ A ∅ 0 y) := by
  obtain ⟨A', h⟩ : ∃ A', A' = A := ⟨A, rfl⟩
  have h' : A = ∅ ∪ range ((ContinuousMap.id S).restrict A') := by
    rw [h, empty_union]
    exact Subtype.range_coe.symm
  subst h'
  exact exists_connecting y

/-- The extension by zero of classes is that of cocycles. -/
theorem mkQ_extension (h : IsPairGluing A B C f g) {x : relativeCohomology ℤ S ℤ A 1}
    {n : relCocycles A} (hn : (LinearMap.range (relCoboundary A)).mkQ n = relH1Equiv A x) :
    (LinearMap.range (relCoboundary C)).mkQ (h.extension.φ₁ n) =
      relH1Equiv C (extend h one_lt_two x) := by
  obtain ⟨hf, w, rfl, hz⟩ := (isExtension_iff h one_lt_two (x := x)).2 rfl
  obtain ⟨c, hc⟩ := (LinearMap.range _).mkQ_surjective (relH1Equiv _ w)
  obtain ⟨m, hm⟩ := (Submodule.Quotient.eq _).1 (hn.trans (relH1Equiv_map (h := hf) hc).symm)
  have hc' : h.extension.φ₁ ((relRestrict f hf).φ₁ c) =
      (relRestrict (.id Z) (fun _ hz => .inl hz : MapsTo (ContinuousMap.id Z) C _)).φ₁ c :=
    relCocycles_ext h.left h.right h.mem_range (fun p => h.extension_map _ p) fun p =>
      (h.extension_map_right _ p).trans (c.2.eq_zero _ fun t => .inr ⟨p t, rfl⟩).symm
  rw [← hz]
  refine Eq.trans ?_ (relH1Equiv_map hc)
  refine (Submodule.Quotient.eq _).2 (LinearMap.mem_range.2 ⟨h.extension.φ₀ m, ?_⟩)
  rw [← hc', ← map_sub, ← hm]
  exact h.extension.comm m

theorem extension_comp_left (h : IsPairGluing A (∅ : Set T) (∅ : Set Z) f g) (hA : HasPart A) :
    h.extension.comp (relRestrict f (mapsTo_empty f ∅)) = hA.extension :=
  h.extension_left.trans hA.extension_left.symm

theorem relRestrict_comp_part (hk : ∀ x, g (k x) = f x) :
    (relRestrict f (mapsTo_empty f (∅ : Set Z))).comp
        (relRestrict ((ContinuousMap.id S).restrict A) (mapsTo_empty _ (∅ : Set S))) =
      (relRestrict g (mapsTo_empty g (∅ : Set Z))).comp (relRestrict k (mapsTo_empty k ∅)) :=
  relRestrict_congr (f := f.comp ((ContinuousMap.id S).restrict A)) (g := g.comp k)
    (fun x => (hk x).symm) (mapsTo_empty _ ∅) (mapsTo_empty _ ∅)

variable (S T) in
/-- The cohomology of two spaces in degree `0` in terms of functions on points. -/
def prodH0Equiv : (relativeCohomology ℤ S ℤ ∅ 0 × relativeCohomology ℤ T ℤ ∅ 0) ≃ₗ[ℤ]
    LinearMap.ker ((relCoboundary (∅ : Set S)).prodMap (relCoboundary (∅ : Set T))) :=
  ((relH0Equiv ∅).prodCongr (relH0Equiv ∅)).trans (kerProdEquiv _ _)

variable (S T) in
/-- The cohomology of two spaces in degree `1` in terms of functions on paths. -/
def prodH1Equiv : (relativeCohomology ℤ S ℤ ∅ 1 × relativeCohomology ℤ T ℤ ∅ 1) ≃ₗ[ℤ] _ ⧸
    LinearMap.range ((relCoboundary (∅ : Set S)).prodMap (relCoboundary (∅ : Set T))) :=
  ((relH1Equiv ∅).prodCongr (relH1Equiv ∅)).trans (cokerProdEquiv _ _).symm

section Value

variable {ζ : detLine (relCoboundary (∅ : Set Z))} {α : detLine (relCoboundary (∅ : Set A))}
  {ω : detLine ((relCoboundary (∅ : Set S)).prodMap (relCoboundary (∅ : Set T)))} {p q r u e : ℕ}
  {z₀ : Basis (Fin p) ℤ (relativeCohomology ℤ Z ℤ ∅ 0)}
  {z₁ : Basis (Fin (r + u)) ℤ (relativeCohomology ℤ Z ℤ ∅ 1)}
  {v : Basis (Fin (r + q)) ℤ (relativeCohomology ℤ A ℤ ∅ 0)}
  {w : Basis (Fin e) ℤ (relativeCohomology ℤ A ℤ ∅ 1)}
  {x₀ : Basis (Fin (p + q)) ℤ (relativeCohomology ℤ S ℤ ∅ 0 × relativeCohomology ℤ T ℤ ∅ 0)}
  {x₁ : Basis (Fin (u + e)) ℤ (relativeCohomology ℤ S ℤ ∅ 1 × relativeCohomology ℤ T ℤ ∅ 1)}

/-- The value of a product at bases that are adapted to the Mayer–Vietoris sequence. -/
theorem baseValue_eq_of_adapted (hA : HasPart A) (h : IsPairGluing A (∅ : Set T) (∅ : Set Z) f g)
    (hk : ∀ x, g (k x) = f x)
    (H : IsProduct
      (squareProd (relRestrict f (mapsTo_empty f ∅)) (relRestrict g (mapsTo_empty g ∅)))
      (squareDiff (relRestrict ((ContinuousMap.id S).restrict A) (mapsTo_empty _ ∅))
        (relRestrict k (mapsTo_empty k ∅))) ζ α ω)
    (h₀ : ∀ i, toPieces f g 0 (z₀ i) = x₀ (i.castAdd q))
    (h₁ : ∀ i : Fin q, toPart k 0 (x₀ (i.natAdd p)) = v (i.natAdd r))
    (h₂ : ∀ i : Fin r, fromPart h (v (i.castAdd q)) = z₁ (i.castAdd u))
    (h₃ : ∀ i : Fin u, toPieces f g 1 (z₁ (i.natAdd r)) = x₁ (i.castAdd e))
    (h₄ : ∀ i, toPart k 1 (x₁ (i.natAdd u)) = w i) :
    baseValue ω (x₀.map (prodH0Equiv S T)) (x₁.map (prodH1Equiv S T)) =
      (-1) ^ (u * (q + e)) * baseValue ζ (z₀.map (relH0Equiv ∅)) (z₁.map (relH1Equiv ∅)) *
        baseValue α (v.map (relH0Equiv ∅)) (w.map (relH1Equiv ∅)) := by
  refine H.baseValue_eq (isShortExact_squareProd hA.isShortExact h.isShortExact
    (extension_comp_left h hA) (relRestrict_comp_part hk)) (fun i => ?_) (fun i => ?_) (fun i => ?_)
      (fun i => ?_) fun i => ?_
  · rw [Basis.map_apply, Basis.map_apply, ← h₀]
    exact Prod.ext (relH0Equiv_map _).symm (relH0Equiv_map _).symm
  · rw [Basis.map_apply, Basis.map_apply, ← h₁, toPart, LinearMap.coprod_apply, LinearMap.neg_apply,
      map_add, map_neg, Submodule.coe_add, Submodule.coe_neg, relH0Equiv_map, relH0Equiv_map]
    rfl
  · obtain ⟨m, n, hm, hmn, hn⟩ := exists_connecting_part (v (i.castAdd q))
    refine ⟨(m, 0), h.extension.φ₁ n, ?_, ?_, ?_⟩
    · rw [Basis.map_apply, ← hm]
      exact (congrArg (HAdd.hAdd _) (map_zero (-(relRestrict k (mapsTo_empty k ∅)).φ₀))).trans
        (add_zero _)
    · refine Prod.ext (hmn.trans ?_) ((map_zero (relCoboundary ∅)).trans ?_)
      · exact (LinearMap.congr_fun (congrArg Square.φ₁ h.extension_left) n).symm
      · exact (LinearMap.congr_fun (congrArg Square.φ₁ h.extension_right) n).symm
    · rw [Basis.map_apply, ← h₂]
      exact mkQ_extension h hn
  · obtain ⟨n, hn⟩ := (LinearMap.range _).mkQ_surjective (relH1Equiv ∅ (z₁ (i.natAdd r)))
    refine ⟨n, hn, (cokerProdEquiv _ _).injective ((cokerProdEquiv_mkQ _ _ _ _).trans ?_)⟩
    refine Eq.trans ?_ (((cokerProdEquiv _ _).apply_symm_apply _).trans
      (congrArg _ (h₃ i).symm)).symm
    exact Prod.ext (relH1Equiv_map hn) (relH1Equiv_map hn)
  · obtain ⟨m, hm⟩ := (LinearMap.range _).mkQ_surjective (relH1Equiv ∅ (x₁ (i.natAdd u)).1)
    obtain ⟨n, hn⟩ := (LinearMap.range _).mkQ_surjective (relH1Equiv ∅ (x₁ (i.natAdd u)).2)
    refine ⟨(m, n), (cokerProdEquiv _ _).injective ((cokerProdEquiv_mkQ _ _ _ _).trans ?_), ?_⟩
    · exact (Prod.ext hm hn).trans ((cokerProdEquiv _ _).apply_symm_apply _).symm
    · rw [Basis.map_apply, ← h₄, toPart, LinearMap.coprod_apply, LinearMap.neg_apply, map_add,
        map_neg, ← relH1Equiv_map hm, ← relH1Equiv_map hn, ← map_neg, ← map_add]
      rfl

/-- The value of a product at bases that correspond under the Mayer–Vietoris sequence. -/
theorem baseValue_eq_of_corresponds (hA : HasPart A)
    (h : IsPairGluing A (∅ : Set T) (∅ : Set Z) f g) (hk : ∀ x, g (k x) = f x)
    (H : IsProduct
      (squareProd (relRestrict f (mapsTo_empty f ∅)) (relRestrict g (mapsTo_empty g ∅)))
      (squareDiff (relRestrict ((ContinuousMap.id S).restrict A) (mapsTo_empty _ ∅))
        (relRestrict k (mapsTo_empty k ∅))) ζ α ω)
    (H' : Corresponds (toPieces f g 0) (toPart k 0) (fromPart h) (toPieces f g 1) (toPart k 1)
      z₀ x₀ v z₁ x₁ w) :
    baseValue ω (x₀.map (prodH0Equiv S T)) (x₁.map (prodH1Equiv S T)) =
      (-1) ^ (u * (q + e)) * baseValue ζ (z₀.map (relH0Equiv ∅)) (z₁.map (relH1Equiv ∅)) *
        baseValue α (v.map (relH0Equiv ∅)) (w.map (relH1Equiv ∅)) := by
  obtain ⟨y₀, y₁, y₂, y₃, y₄, y₅, h₀, h₁, h₂, h₃, h₄, hy⟩ := H'.exists_adapted
    (injective_toPieces h) (exact_toPieces_toPart h hk) (exact_toPart_fromPart h hk)
    (exact_fromPart_toPieces h) (exact_toPieces_toPart_one h hk) (surjective_toPart hA)
  rw [baseValue_eq_det_mul ω (y₁.map _) _ (y₄.map (prodH1Equiv S T)),
    baseValue_eq_det_mul ζ (y₀.map (relH0Equiv ∅)) _ (y₃.map (relH1Equiv ∅)),
    baseValue_eq_det_mul α (y₂.map (relH0Equiv ∅)) _ (y₅.map (relH1Equiv ∅)),
    baseValue_eq_of_adapted hA h hk H h₀ h₁ h₂ h₃ h₄]
  simp only [det_map_map]
  rw [det_comm x₀, det_comm z₀, det_comm v, hy]
  ring

end Value

/-- The resolution of the cochains of a pair that bases of its cohomology give. -/
def basesRes {m n : ℕ} (x : Basis (Fin m) ℤ (relativeCohomology ℤ S ℤ A 0))
    (y : Basis (Fin n) ℤ (relativeCohomology ℤ S ℤ A 1)) : Res (relCoboundary A) :=
  ⟨_, isQuis_basisApprox (x.map (relH0Equiv A)) (y.map (relH1Equiv A))
    fun _ => surjInv_eq (Submodule.mkQ_surjective _) _⟩

/-- The value of a product at the sums of bases of the cohomology of two spaces. -/
theorem baseValue_sum {σ : detLine (relCoboundary (∅ : Set S))}
    {τ : detLine (relCoboundary (∅ : Set T))}
    {ω : detLine ((relCoboundary (∅ : Set S)).prodMap (relCoboundary (∅ : Set T)))}
    (h : IsProduct (squareInl _ _) (squareSnd _ _) σ τ ω) {l l' m n a c : ℕ}
    (x₀ : Basis (Fin m) ℤ (relativeCohomology ℤ S ℤ ∅ 0))
    (x₁ : Basis (Fin a) ℤ (relativeCohomology ℤ S ℤ ∅ 1))
    (y₀ : Basis (Fin n) ℤ (relativeCohomology ℤ T ℤ ∅ 0))
    (y₁ : Basis (Fin c) ℤ (relativeCohomology ℤ T ℤ ∅ 1)) (e : m + n = l) (e' : a + c = l') :
    baseValue ω (((x₀.prod y₀).reindex (finSumFinEquiv.trans (finCongr e))).map (prodH0Equiv S T))
      (((x₁.prod y₁).reindex (finSumFinEquiv.trans (finCongr e'))).map (prodH1Equiv S T)) =
        (-1) ^ (a * (n + c)) * baseValue σ (x₀.map (relH0Equiv ∅)) (x₁.map (relH1Equiv ∅)) *
          baseValue τ (y₀.map (relH0Equiv ∅)) (y₁.map (relH1Equiv ∅)) := by
  subst e e'
  rw [← baseValue_prod h]
  congr 1

/-- The values of orientations of `Z` and `A` and of the two pieces at bases that correspond under
the Mayer–Vietoris sequence. -/
theorem toPair_mul_toPair (hA : HasPart A) (h : IsPairGluing A (∅ : Set T) (∅ : Set Z) f g)
    (hk : ∀ x, g (k x) = f x) {P : Orient A} {α : Orient (∅ : Set A)} {σ : Orient (∅ : Set S)}
    {τ : Orient (∅ : Set T)} {ζ : Orient (∅ : Set Z)}
    (hσ : IsProduct hA.extension (relRestrict ((ContinuousMap.id S).restrict A) hA.mapsTo_right)
      P.toLine α.toLine σ.toLine)
    (hζ : IsProduct h.extension (relRestrict g h.mapsTo_right) P.toLine τ.toLine ζ.toLine)
    {p q r u e m n a c : ℕ} {z₀ : Basis (Fin p) ℤ (relativeCohomology ℤ Z ℤ ∅ 0)}
    {z₁ : Basis (Fin (r + u)) ℤ (relativeCohomology ℤ Z ℤ ∅ 1)}
    {v : Basis (Fin (r + q)) ℤ (relativeCohomology ℤ A ℤ ∅ 0)}
    {w : Basis (Fin e) ℤ (relativeCohomology ℤ A ℤ ∅ 1)}
    {x₀ : Basis (Fin m) ℤ (relativeCohomology ℤ S ℤ ∅ 0)}
    {x₁ : Basis (Fin a) ℤ (relativeCohomology ℤ S ℤ ∅ 1)}
    {y₀ : Basis (Fin n) ℤ (relativeCohomology ℤ T ℤ ∅ 0)}
    {y₁ : Basis (Fin c) ℤ (relativeCohomology ℤ T ℤ ∅ 1)} {e₀ : m + n = p + q} {e₁ : a + c = u + e}
    (H : Corresponds (toPieces f g 0) (toPart k 0) (fromPart h) (toPieces f g 1) (toPart k 1) z₀
      ((x₀.prod y₀).reindex (finSumFinEquiv.trans (finCongr e₀))) v z₁
      ((x₁.prod y₁).reindex (finSumFinEquiv.trans (finCongr e₁))) w) :
    ζ.toPair.1 _ _ z₀ z₁ * α.toPair.1 _ _ v w =
      (-1) ^ ((n + c) * (r + q + e) + u * (q + e) + a * (n + c)) *
        (σ.toPair.1 _ _ x₀ x₁ * τ.toPair.1 _ _ y₀ y₁) := by
  obtain ⟨rk⟩ := P.nonempty_res
  obtain ⟨ω, hω⟩ := exists_isProduct (isShortExact_inl_snd _ _) (basesRes x₀ x₁) (basesRes y₀ y₁)
    σ.toLine τ.toLine
  obtain ⟨ω', hω'⟩ := exists_isProduct (isShortExact_squareProd hA.isShortExact h.isShortExact
    (extension_comp_left h hA) (relRestrict_comp_part hk)) (basesRes z₀ z₁) (basesRes v w) ζ.toLine
      α.toLine
  have key := eq_smul_of_isProduct hA.isShortExact h.isShortExact (extension_comp_left h hA)
    (relRestrict_comp_part hk) rk (basesRes y₀ y₁) (basesRes v w) hσ hζ hω hω'
  have h₁ := baseValue_sum hω x₀ x₁ y₀ y₁ e₀ e₁
  rw [key] at h₁
  have h₂ : (-1) ^ ((n + c) * (r + q + e)) * baseValue ω' _ _ = _ := h₁
  rw [baseValue_eq_of_corresponds hA h hk hω' H] at h₂
  have h₃ : (-1 : ℤ) ^ ((n + c) * (r + q + e) + u * (q + e)) *
      (-1) ^ ((n + c) * (r + q + e) + u * (q + e)) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  refine Units.ext (Eq.trans ?_
    ((congrArg ((-1) ^ ((n + c) * (r + q + e) + u * (q + e)) * ·) h₂).trans ?_))
  · rw [Units.val_mul, Orientation.toPair_apply, Orientation.toPair_apply]
    linear_combination (-baseValue ζ.toLine (z₀.map (relH0Equiv ∅)) (z₁.map (relH1Equiv ∅)) *
      baseValue α.toLine (v.map (relH0Equiv ∅)) (w.map (relH1Equiv ∅))) * h₃
  · push_cast
    rw [Orientation.toPair_apply, Orientation.toPair_apply]
    ring

end RefinedNotions.DeterminantSequence

end

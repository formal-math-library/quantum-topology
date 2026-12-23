import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.LastStrandGraded
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The recursion of graded dimensions at the last strand

Counting dimensions in the graded presentation gives the graded dimensions of `T^lam` between a
triple with last strand `p` and any triple from those of the smaller algebra.

## Main statements

* `Canon.Stendhal.AddsLastStrand.one_sub_mul_gdim_extend`: the recursion at a black strand.
* `Canon.Stendhal.AddsLastStrand.gdim_extend_of_none`: the recursion at a red strand.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

open scoped Classical
open LaurentPolynomial (T)
open TensorProductAlgebra (corner gdim)

-- submodules of function spaces into quotient algebras need a deeper instance search
set_option maxSynthPendingDepth 3

variable {I : Type u}

namespace AddsLastStrand

variable {m L : ℕ} {lam : Fin m → I → ℕ} {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ}
  {π : Placement lam Λ ν N} {p : Option I} (h : AddsLastStrand π p)
  {k : Type v} [Field k] {D : CartanDatum I} {P : KLRParameters D k}
  {z : Triple N L} (g : h.Degrees P z) (r : h.lengths z → ℤ) (w : Triple ν m)

include h

/-- For dots of positive degree only finitely many powers occur in a degree. -/
lemma exists_bound (hdot : p ≠ none → 0 < g.dot) (δ : ℤ) :
    ∃ M : ℕ, ∀ G ∈ h.gradedCoeffs g r w δ, ∀ c, M ≤ c → G c = 0 := by
  by_cases hp : p = none
  · exact ⟨1, fun G hG c hc => hG.2 hp c (by omega)⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ n < b, TensorProductAlgebra.degreePiece P lam ν n = ⊥ := by
    obtain ⟨b, hb⟩ := (WellFoundedGT.finite_ne_bot_of_iSupIndep
      (isInternal_quotient_degreePiece P lam ν).submodule_iSupIndep).bddBelow
    exact ⟨b, fun n hn => by_contra fun h' => absurd (hb h') (not_le.2 hn)⟩
  refine ⟨(∑ d, |δ - r d - b|).toNat + 1, fun G hG c hc => funext fun d => ?_⟩
  have h1 := (hG.1 c d).1
  rw [hb _ ?_] at h1
  · exact (Submodule.mem_bot k).1 h1
  have h2 : |δ - r d - b| ≤ ∑ d, |δ - r d - b| :=
    Finset.single_le_sum (f := fun d => |δ - r d - b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ d)
  have h3 : (c : ℤ) ≤ c * g.dot := by
    nlinarith [hdot hp, (Int.natCast_nonneg c)]
  have h4 : δ - r d - b ≤ |δ - r d - b| := le_abs_self _
  omega

/-- Homogeneous coefficient families form a finite dimensional space. -/
lemma finiteDimensional_gradedCoeffs (hdot : p ≠ none → 0 < g.dot) (δ : ℤ) :
    FiniteDimensional k (h.gradedCoeffs g r w δ) := by
  obtain ⟨M, hM⟩ := h.exists_bound g r w hdot δ
  let f : h.gradedCoeffs g r w δ →ₗ[k] Fin M → h.lengths z → TensorProductAlgebra P lam ν :=
    LinearMap.pi fun c => (Finsupp.lapply (c : ℕ)).comp (Submodule.subtype _)
  refine FiniteDimensional.of_injective f fun G G' hGG => Subtype.ext (Finsupp.ext fun c => ?_)
  rcases lt_or_ge c M with hc | hc
  · exact congrFun hGG ⟨c, hc⟩
  · rw [hM _ G.2 c hc, hM _ G'.2 c hc]

/-- Coefficients are their constant term and a shift of coefficients. -/
def gradedCoeffsEquiv (hp : p ≠ none) (δ : ℤ) : h.gradedCoeffs g r w δ ≃ₗ[k]
    h.gradedCoeffs g r w (δ - g.dot) × ((d : h.lengths z) →
      corner P lam w (h.inner z d) (δ - r d)) where
  toFun G := (⟨Finsupp.comapDomain Nat.succ G.1 Nat.succ_injective.injOn, fun c d => by
      have := G.2.1 (c + 1) d
      rw [show δ - g.dot - c * g.dot - r d = δ - (c + 1 : ℕ) * g.dot - r d by push_cast; ring]
      exact this, fun h' => absurd h' hp⟩,
    fun d => ⟨G.1 0 d, by simpa using G.2.1 0 d⟩)
  map_add' _ _ := Prod.ext (Subtype.ext <| Finsupp.ext fun _ => rfl) rfl
  map_smul' _ _ := Prod.ext (Subtype.ext <| Finsupp.ext fun _ => rfl) rfl
  invFun v := ⟨Finsupp.single 0 (fun d => (v.2 d : TensorProductAlgebra P lam ν)) +
      Finsupp.mapDomain Nat.succ v.1.1, fun c d => by
    rcases c with _ | c
    · simp [Finsupp.mapDomain_of_notMem_range]
    · have := v.1.2.1 c d
      rw [show δ - g.dot - c * g.dot - r d = δ - (c + 1 : ℕ) * g.dot - r d by push_cast; ring]
        at this
      simpa [Finsupp.mapDomain_apply Nat.succ_injective] using this,
    fun h' => absurd h' hp⟩
  left_inv G := Subtype.ext <| Finsupp.ext fun c => by
    rcases c with _ | c
    · simp [Finsupp.mapDomain_of_notMem_range]
    · simp [Finsupp.mapDomain_apply Nat.succ_injective, Finsupp.comapDomain_apply]
  right_inv v := Prod.ext
    (Subtype.ext <| Finsupp.ext fun c => by
      simp [Finsupp.mapDomain_apply Nat.succ_injective, Finsupp.comapDomain_apply])
    (funext fun d => Subtype.ext <| by simp [Finsupp.mapDomain_of_notMem_range])

/-- The step in the degree. -/
lemma finrank_gradedCoeffs (hp : p ≠ none) (hdot : p ≠ none → 0 < g.dot) (δ : ℤ) :
    (Module.finrank k (h.gradedCoeffs g r w δ) : ℤ) =
      Module.finrank k (h.gradedCoeffs g r w (δ - g.dot)) +
        ∑ d : h.lengths z, (gdim P lam w (h.inner z d)).coeff (δ - r d) := by
  have := h.finiteDimensional_gradedCoeffs g r w hdot (δ - g.dot)
  rw [(h.gradedCoeffsEquiv g r w hp δ).finrank_eq, Module.finrank_prod,
    Module.finrank_pi_fintype, Nat.cast_add, Nat.cast_sum]
  simp [TensorProductAlgebra.coeff_gdim]

variable (P z) in
/-- The diagram of homogeneous coefficients, as a map into the corner. -/
def evalCorner (g : h.Degrees P z) (w : Triple ν m) (δ : ℤ) :
    h.gradedCoeffs g g.cycle w δ →ₗ[k] corner P Λ (h.extend w) z δ :=
  ((h.evalT P z).comp (Submodule.subtype _)).codRestrict _ fun G => h.evalT_mem_corner g G.2

lemma evalCorner_surjective (δ : ℤ) : Function.Surjective (h.evalCorner P z g w δ) := fun y => by
  obtain ⟨G, hG, hGy⟩ := h.exists_mem_gradedCoeffs_evalT_eq g y.2
  exact ⟨⟨G, hG⟩, Subtype.ext hGy⟩

/-- The dimensions in the exact sequence of a black last strand. -/
lemma finrank_gradedCoeffs_cycle (hp : p ≠ none) (hdot : p ≠ none → 0 < g.dot) (δ : ℤ) :
    Module.finrank k (h.gradedCoeffs g g.cycle w δ) =
      Module.finrank k (corner P Λ (h.extend w) z δ) +
        Module.finrank k (h.gradedCoeffs g g.rel w δ) := by
  have := h.finiteDimensional_gradedCoeffs g g.cycle w hdot δ
  rw [← LinearMap.finrank_range_add_finrank_ker (h.evalCorner P z g w δ),
    LinearMap.range_eq_top.2 (h.evalCorner_surjective g w δ), finrank_top]
  congr 1
  let f : h.gradedCoeffs g g.rel w δ →ₗ[k] LinearMap.ker (h.evalCorner P z g w δ) :=
    (((h.relationMap P z).comp (Submodule.subtype _)).codRestrict (h.gradedCoeffs g g.cycle w δ)
      fun H => h.relationMap_mem_gradedCoeffs g hp H.2).codRestrict _ fun H => by
        rw [LinearMap.mem_ker]
        refine Subtype.ext (h.evalT_relations ?_)
        rw [h.relations_eq_range hp]
        exact ⟨H.1, rfl⟩
  refine (LinearEquiv.ofBijective f ⟨fun H H' e => Subtype.ext (sub_eq_zero.1 ?_), fun G => ?_⟩
    ).finrank_eq.symm
  · have e' : h.relationMap P z H.1 = h.relationMap P z H'.1 :=
      congrArg (Subtype.val ∘ Subtype.val) e
    exact h.relationMap_eq_zero hp
      (h.mem_quotientCoeffs_of_mem g (sub_mem H.2 H'.2)) (by rw [map_sub, e', sub_self])
  · obtain ⟨H, hH, e⟩ := h.exists_relationMap_eq g hp G.1.2 (congrArg Subtype.val G.2)
    exact ⟨⟨H, hH⟩, Subtype.ext (Subtype.ext e)⟩

/-- The recursion at a black last strand. -/
theorem one_sub_mul_gdim_extend (hp : p ≠ none) (hdot : p ≠ none → 0 < g.dot) :
    (1 - T g.dot) * gdim P Λ (h.extend w) z =
      ∑ d : h.lengths z, (T (g.cycle d) - T (g.rel d)) * gdim P lam w (h.inner z d) := by
  have hT : ∀ (a : ℤ) (f : LaurentPolynomial ℤ) (n : ℤ), (T a * f).coeff n = f.coeff (n - a) :=
    fun a f n => by
      rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]
  refine LaurentPolynomial.ext fun δ => ?_
  simp only [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_sub_distrib, hT]
  have e1 := congrArg (Nat.cast (R := ℤ)) (h.finrank_gradedCoeffs_cycle g w hp hdot δ)
  have e2 := congrArg (Nat.cast (R := ℤ)) (h.finrank_gradedCoeffs_cycle g w hp hdot (δ - g.dot))
  push_cast at e1 e2
  rw [TensorProductAlgebra.coeff_gdim, TensorProductAlgebra.coeff_gdim]
  linarith [h.finrank_gradedCoeffs g g.cycle w hp hdot δ,
    h.finrank_gradedCoeffs g g.rel w hp hdot δ]

/-- The recursion at a red last strand. -/
theorem gdim_extend_of_none (hp : p = none) :
    gdim P Λ (h.extend w) z =
      ∑ d : h.lengths z, T (g.cycle d) * gdim P lam w (h.inner z d) := by
  refine LaurentPolynomial.ext fun δ => ?_
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [TensorProductAlgebra.coeff_gdim]
  have hT : ∀ (a : ℤ) (f : LaurentPolynomial ℤ) (n : ℤ), (T a * f).coeff n = f.coeff (n - a) :=
    fun a f n => by
      rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]
  simp only [hT, TensorProductAlgebra.coeff_gdim, ← Nat.cast_sum]
  rw [← Module.finrank_pi_fintype k]
  refine congrArg Nat.cast (LinearEquiv.finrank_eq ?_)
  refine (LinearEquiv.ofBijective (h.evalCorner P z g w δ)
    ⟨fun G G' e => Subtype.ext (sub_eq_zero.1 ?_), h.evalCorner_surjective g w δ⟩).symm ≪≫ₗ ?_
  · have e0 : h.evalT P z (G.1 - G'.1) = 0 := by
      rw [map_sub, show h.evalT P z G.1 = h.evalT P z G'.1 from congrArg Subtype.val e, sub_self]
    have hm := sub_mem G.2 G'.2
    rwa [h.evalT_eq_zero_iff (h.mem_quotientCoeffs_of_mem g hm) hm.2, h.relations_eq_bot hp,
      Submodule.mem_bot] at e0
  · exact
      { toFun := fun G d => ⟨G.1 0 d, by simpa using G.2.1 0 d⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v => ⟨Finsupp.single 0 fun d => (v d : TensorProductAlgebra P lam ν),
          fun c d => by
            rcases c with _ | c
            · simp
            · simp,
          fun _ c hc => Finsupp.single_eq_of_ne hc⟩
        left_inv := fun G => Subtype.ext <| Finsupp.ext fun c => by
          rcases eq_or_ne c 0 with rfl | hc
          · simp
          · simp [Finsupp.single_eq_of_ne hc, G.2.2 hp c hc]
        right_inv := fun v => funext fun d => Subtype.ext <| by simp }

end AddsLastStrand

end Canon.Stendhal

end

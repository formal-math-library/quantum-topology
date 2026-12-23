import Canon.Lemmas.SharedLemmasB.Proofs.AmenableSubfactor
import Canon.Lemmas.Subfactor.TowerRelativeCommutantIso

/-!
# Jones towers by subalgebras of one algebra and by a sequence of factors

The official Jones tower of an inclusion `N ⊆ M` of factors of type II₁ is a sequence of
subalgebras `T k` of one star-algebra, with projections `e k` and a trace. Some proofs take a
subfactor `P` of a factor without a Hilbert space and a sequence of factors with inclusions of each
in the next, `Canon.Subfactor.JonesTower P`. When `P` is a copy of `N ⊆ M`, the two notions agree:
subalgebras, projections and a trace form a Jones tower of `N ⊆ M` exactly when a Jones tower of `P`
maps onto them.

## Main results

* `Published3.Links.isJonesTower_of_starAlgHom`: images of Jones towers are Jones towers.
* `Published3.Links.exists_starAlgHom_of_isJonesTower`: each Jones tower of `P` maps onto each
  Jones tower of `N ⊆ M`.
* `Published3.Links.isJonesTower_iff_exists_jonesTower`: the comparison of the two notions.
* `Published3.Links.mem_higherRelativeCommutant_iff_relativeCommutant`: the relative commutants.
-/

namespace Published3.Links

open Subfactor
open Canon.FiniteVonNeumannAlgebra (tr)

universe u v w

section Image

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {C : Type v} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {t : B →ₗ[ℂ] ℂ}
  {U : ℕ → StarSubalgebra ℂ C} {d : ℕ → C} {s : C →ₗ[ℂ] ℂ}

/-- A homomorphism that preserves the traces carries the algebraic properties of a Jones tower to
the image. -/
theorem isAlgebraicJonesTower_of_starAlgHom (h : IsAlgebraicJonesTower T e t) (φ : B →⋆ₐ[ℂ] C)
    (hT : ∀ k y, y ∈ U k ↔ ∃ x ∈ T k, φ x = y) (he : ∀ k, φ (e k) = d k)
    (ht : ∀ x, s (φ x) = t x) : IsAlgebraicJonesTower U d s := by
  refine ⟨fun k y hy => ?_, ?_, fun k x hx y hy => ?_, fun k y hy hy0 => ?_, ?_, fun k => ?_,
    fun k y hy => ?_, fun k => ?_, fun k y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (hT k y).1 hy
    exact (hT _ _).2 ⟨x, h.mono k hx, rfl⟩
  · rw [← map_one φ, ht, h.tr_one]
  · obtain ⟨x, hx', rfl⟩ := (hT k x).1 hx
    obtain ⟨y, hy', rfl⟩ := (hT k y).1 hy
    rw [← map_mul, ← map_mul, ht, ht, h.tr_mul_comm k x hx' y hy']
  · obtain ⟨x, hx, rfl⟩ := (hT k y).1 hy
    rw [← map_star, ← map_mul, ht]
    exact h.tr_star_mul_self_pos k x hx fun h0 => hy0 (by rw [h0, map_zero])
  · rw [← he, h.e_zero, map_zero]
  · rw [← he]
    exact (h.e_isStarProjection k).map φ
  · obtain ⟨x, hx, rfl⟩ := (hT _ y).1 hy
    obtain ⟨w, hw, hwx, hwe⟩ := h.e_mul_mul_e k x hx
    refine ⟨φ w, (hT _ _).2 ⟨w, hw, rfl⟩, fun z hz => ?_, ?_⟩
    · obtain ⟨z, hz', rfl⟩ := (hT k z).1 hz
      rw [← map_mul, ← map_mul, ht, ht, hwx z hz']
    · rw [← he, ← map_mul, ← map_mul, ← map_mul, hwe]
  · have h1 := congrArg (Submodule.map φ.toAlgHom.toLinearMap) (h.span_eq k)
    rw [Submodule.map_span] at h1
    refine (congrArg (Submodule.span ℂ) (Set.ext fun z => ⟨?_, ?_⟩)).trans
      (h1.trans (Submodule.ext fun z => (hT (k + 2) z).symm))
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨x, hx', rfl⟩ := (hT _ x).1 hx
      obtain ⟨y, hy', rfl⟩ := (hT _ y).1 hy
      exact ⟨_, ⟨x, hx', y, hy', rfl⟩, by rw [← he]; simp⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨φ x, (hT _ _).2 ⟨x, hx, rfl⟩, φ y, (hT _ _).2 ⟨y, hy, rfl⟩, by rw [← he]; simp⟩
  · obtain ⟨x, hx, rfl⟩ := (hT _ y).1 hy
    rw [← he, ← he, ← map_mul, ht, ht, ht, h.markov k x hx]

/-- A homomorphism that preserves the traces carries a Jones tower of `N ⊆ M` to a Jones tower of
`N ⊆ M`. -/
theorem isJonesTower_of_starAlgHom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (h : IsJonesTower N M T e t) (φ : B →⋆ₐ[ℂ] C)
    (hT : ∀ k y, y ∈ U k ↔ ∃ x ∈ T k, φ x = y) (he : ∀ k, φ (e k) = d k)
    (ht : ∀ x, s (φ x) = t x) : IsJonesTower N M U d s := by
  obtain ⟨ι, hι, hιt⟩ := h.exists_equiv
  have hinj : ∀ k, ∀ x ∈ T k, φ x = 0 → x = 0 := fun k x hx hx0 =>
    h.isAlgebraic.eq_zero_of_tr_star_mul_self hx (by rw [← ht, map_mul, hx0, mul_zero, map_zero])
  let ψ : T 1 ≃⋆ₐ[ℂ] U 1 := StarAlgEquiv.ofBijective
    ((φ.comp (T 1).subtype).codRestrict (U 1) fun x => (hT 1 _).2 ⟨x, x.2, rfl⟩)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx =>
      Subtype.ext (hinj 1 x x.2 (congrArg Subtype.val hx)), fun y => by
        obtain ⟨x, hx, hxy⟩ := (hT 1 y).1 y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  refine isJonesTower_of_isAlgebraicJonesTower h.isIIOneFactor_fst h.isIIOneFactor_snd h.le
    h.index_ne_top (isAlgebraicJonesTower_of_starAlgHom h.isAlgebraic φ hT he ht)
    ⟨ι.trans ψ, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun τ hτ x => (ht _).trans (hιt τ hτ x)⟩
  · obtain ⟨y, hy, hyx⟩ := (hT 0 _).1 hx
    have h1 := hinj 1 (y - ι x) (sub_mem (h.level_le_succ 0 hy) (ι x).2)
      (by rw [map_sub, hyx]; exact sub_self _)
    exact (hι x).1 (sub_eq_zero.1 h1 ▸ hy)
  · exact (hT 0 _).2 ⟨ι x, (hι x).2 hx, rfl⟩

end Image

section Copy

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ} {M' : Type v} [CStarAlgebra M']
  [Canon.FiniteVonNeumannAlgebra M'] [Canon.IIOneFactor M']
  {θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra} {P : Canon.Subfactor M'}
  {B : Type w} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {t : B →ₗ[ℂ] ℂ}

/-- Let `P` be a copy of the inclusion `N ⊆ M` of factors of type II₁, traces included. Each Jones
tower of `P` maps onto each official Jones tower of `N ⊆ M`: injective maps of its factors onto
the levels keep the inclusions, the Jones projections and the traces. -/
theorem exists_starAlgHom_of_isJonesTower (hτ : M.IsTrace τ) (hθ : ∀ x, tr x = τ (θ x))
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) (hT : IsJonesTower N M T e t) (S : P.JonesTower) :
    ∃ ψ : ∀ n, S.obj n →⋆ₐ[ℂ] B, (∀ n, Function.Injective (ψ n)) ∧
      (∀ n x, x ∈ T n ↔ ∃ X, ψ n X = x) ∧ (∀ n X, ψ (n + 1) (S.incl n X) = ψ n X) ∧
      (∀ n, ψ (n + 2) (S.proj n) = e (n + 1)) ∧ ∀ n X, t (ψ n X) = tr X := by
  obtain ⟨U, d, hU, hd, hJ⟩ := exists_isJonesTower_union hT.isIIOneFactor_fst hT.isIIOneFactor_snd
    hT.le hτ hT.index_ne_top θ hθ P hP S
  obtain ⟨Ξ, hΞ, hΞd, hΞt⟩ := hJ.exists_starAlgEquiv_iSup hT
  have hmem : ∀ n X, S.toUnion n X ∈ (⨆ k, U k : StarSubalgebra ℂ S.Union) := fun n X =>
    le_iSup U n ((hU n _).2 ⟨X, rfl⟩)
  let ψ : ∀ n, S.obj n →⋆ₐ[ℂ] B := fun n => ((⨆ k, T k : StarSubalgebra ℂ B).subtype.comp
    Ξ.toStarAlgHom).comp ((S.toUnion n).codRestrict _ (hmem n))
  have hψ : ∀ n X, ψ n X = Ξ ⟨S.toUnion n X, hmem n X⟩ := fun n X => rfl
  refine ⟨ψ, fun n X Y h => ?_, fun n x => ⟨fun hx => ?_, ?_⟩, fun n X => ?_, fun n => ?_,
    fun n X => ?_⟩
  · exact S.toUnion_injective n (congrArg Subtype.val (Ξ.injective (Subtype.ext h)))
  · have h1 := (hΞ n (Ξ.symm ⟨x, le_iSup T n hx⟩)).1 (by rwa [Ξ.apply_symm_apply])
    obtain ⟨X, hX⟩ := (hU n _).1 h1
    refine ⟨X, ?_⟩
    rw [hψ, show (⟨S.toUnion n X, hmem n X⟩ : (⨆ k, U k : StarSubalgebra ℂ S.Union)) =
      Ξ.symm ⟨x, le_iSup T n hx⟩ from Subtype.ext hX, Ξ.apply_symm_apply]
  · rintro ⟨X, rfl⟩
    exact (hΞ n _).2 ((hU n _).2 ⟨X, rfl⟩)
  · simp only [hψ, S.toUnion_incl]
  · exact hΞd (n + 1) _ (hd n).symm
  · rw [hψ, hΞt]
    exact S.unionTr_toUnion n X

omit [StarModule ℂ B] in
/-- Maps of the factors of a Jones tower that agree along the inclusions agree along the inclusions
into all later factors. -/
theorem map_inclLE {S : P.JonesTower} {ψ : ∀ n, S.obj n →⋆ₐ[ℂ] B}
    (hψ : ∀ n X, ψ (n + 1) (S.incl n X) = ψ n X) {m n : ℕ} (h : m ≤ n) (X : S.obj m) :
    ψ n (S.inclLE h X) = ψ m X := by
  induction n, h using Nat.le_induction with
  | base => rw [S.inclLE_self]; rfl
  | succ n h ih => rw [S.inclLE_succ h, ← ih]; exact hψ n _

/-- When a Jones tower of `P` maps onto the levels `T n`, its higher relative commutants are the
relative commutants of the levels. -/
theorem mem_higherRelativeCommutant_iff_relativeCommutant {S : P.JonesTower}
    {ψ : ∀ n, S.obj n →⋆ₐ[ℂ] B} (hinj : ∀ n, Function.Injective (ψ n))
    (hψT : ∀ n x, x ∈ T n ↔ ∃ X, ψ n X = x) (hψ : ∀ n X, ψ (n + 1) (S.incl n X) = ψ n X)
    {i j : ℕ} (hij : i ≤ j) (X : S.obj j) :
    X ∈ S.higherRelativeCommutant hij ↔ ψ j X ∈ relativeCommutant (T i) (T j) := by
  rw [S.mem_higherRelativeCommutant_iff, Tower.mem_relativeCommutant_iff]
  refine ⟨fun hX => ⟨(hψT j _).2 ⟨X, rfl⟩, fun s hs => ?_⟩, fun hX a => hinj j ?_⟩
  · obtain ⟨a, rfl⟩ := (hψT i s).1 hs
    rw [← map_inclLE hψ hij a, ← map_mul, ← map_mul, hX a]
  · rw [map_mul, map_mul, map_inclLE hψ hij a]
    exact hX.2 _ ((hψT i _).2 ⟨a, rfl⟩)

/-- **Jones towers.** Let `P` be a copy of the inclusion `N ⊆ M` of factors of type II₁, traces
included. Subalgebras `T n` with projections `e n` and a trace `t` are a Jones tower of `N ⊆ M`
exactly when some Jones tower of `P` maps onto them, with its inclusions, its projections and its
traces. -/
theorem isJonesTower_iff_exists_jonesTower (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hτ : M.IsTrace τ) (hθ : ∀ x, tr x = τ (θ x))
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) :
    IsJonesTower N M T e t ↔ e 0 = 0 ∧ ∃ (S : P.JonesTower) (ψ : ∀ n, S.obj n →⋆ₐ[ℂ] B),
      (∀ n x, x ∈ T n ↔ ∃ X, ψ n X = x) ∧ (∀ n X, ψ (n + 1) (S.incl n X) = ψ n X) ∧
      (∀ n, ψ (n + 2) (S.proj n) = e (n + 1)) ∧ ∀ n X, t (ψ n X) = tr X := by
  have hindex := SharedLemmasB.jonesIndex_ne_top_iff_hasFiniteIndex hN hM hNM hτ hθ hP
  constructor
  · intro hT
    obtain ⟨S⟩ := P.nonempty_jonesTower (hindex.1 hT.index_ne_top)
    obtain ⟨ψ, -, hψ⟩ := exists_starAlgHom_of_isJonesTower hτ hθ hP hT S
    exact ⟨hT.e_zero_eq, S, ψ, hψ⟩
  · rintro ⟨he₀, S, ψ, hψT, hψι, hψe, hψt⟩
    have hfin := hindex.2 S.hasFiniteIndex
    obtain ⟨U, d, hU, hd, hJ⟩ := exists_isJonesTower_union hN hM hNM hτ hfin θ hθ P hP S
    let Φ : S.Union →⋆ₐ[ℂ] B :=
      { DirectLimit.Algebra.lift S.obj (fun _ _ h => S.inclLE h) B (fun n => (ψ n).toAlgHom)
          fun _ _ h => map_inclLE hψι h with
        map_star' := fun x => by
          obtain ⟨n, X, rfl⟩ := S.exists_toUnion x
          rw [← map_star]
          exact map_star (ψ n) X }
    have hΦ : ∀ n X, Φ (S.toUnion n X) = ψ n X := fun n X => rfl
    refine isJonesTower_of_starAlgHom hJ Φ (fun n y => ?_) (fun n => ?_) fun x => ?_
    · rw [hψT]
      refine ⟨fun ⟨X, hX⟩ => ⟨_, (hU n _).2 ⟨X, rfl⟩, hX⟩, fun ⟨x, hx, hxy⟩ => ?_⟩
      obtain ⟨X, rfl⟩ := (hU n x).1 hx
      exact ⟨X, hxy⟩
    · cases n with
      | zero => rw [hJ.e_zero_eq, he₀, map_zero]
      | succ n => rw [hd, hΦ, hψe]
    · obtain ⟨n, X, rfl⟩ := S.exists_toUnion x
      rw [hΦ, hψt, S.unionTr_toUnion]

end Copy

end Published3.Links

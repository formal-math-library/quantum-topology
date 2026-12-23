import Canon.Lemmas.OblomkovRozansky.FormsContraction
import Canon.Lemmas.OblomkovRozansky.FreeHilbertAction
import Canon.Lemmas.OblomkovRozansky.NilpotentFiltration
import Canon.MatrixFactorization.Equivariant.Commutator
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The infinitesimal action on a rational representation

The roots of `B` act on a rational representation by locally nilpotent operators with the brackets
of the matrix units (`rootLie_commutator`, `exists_pow_rootLie_eq_zero`), so every vector is killed
by all long words in them (`exists_mem_filtration_rootLie`).  On a module over the functions of
triples with a semilinear action they act by derivations over those of the functions
(`rootLie_smul`).
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup Unit n 1) W} (hρ : IsRationalRep unitFunctions ρ)

include hρ in
/-- The orbit of a vector along a root subgroup is a polynomial curve. -/
theorem orbit_mem_regularMaps (a : Root n 1) (w : W) :
    (fun t => ρ (rootSubgroup a t) w) ∈ regularMaps polyRing W :=
  linearMap_comp_mem_regularMaps (LinearMap.proj () : ((trivialSpace n).Point → W) →ₗ[ℂ] W)
    (BorelSpace.curve_mem (S := trivialSpace n) hρ a (const_mem_regularMaps w))

/-- The infinitesimal action is the derivative of the orbit. -/
theorem rootLie_eq (a : Root n 1) (w : W) :
    rootLie hρ a w = curveDeriv fun t => ρ (rootSubgroup a t) w :=
  (curveDeriv_linearMap (LinearMap.proj () : ((trivialSpace n).Point → W) →ₗ[ℂ] W)
    (BorelSpace.curve_mem (S := trivialSpace n) hρ a (const_mem_regularMaps w))).symm

/-- The commutators of the infinitesimal action. -/
theorem rootLie_commutator (a b : Root n 1) :
    rootLie hρ a * rootLie hρ b - rootLie hρ b * rootLie hρ a =
      (if h : a.Composes b then rootLie hρ (a.comp b h) else 0) -
        if h : b.Composes a then rootLie hρ (b.comp a h) else 0 := by
  refine LinearMap.ext fun w => ?_
  have hconst : ∀ c : Root n 1, (trivialSpace n).lie ρ c (fun _ => w) = fun _ => rootLie hρ c w :=
    fun c => funext fun _ => rfl
  have h := congrFun (BorelSpace.lie_lie_sub (S := trivialSpace n) hρ a b
    (const_mem_regularMaps w)) ()
  rw [hconst a, hconst b] at h
  refine h.trans ?_
  rw [LinearMap.sub_apply]
  refine congrArg₂ (fun u v : W => u - v) ?_ ?_ <;> split_ifs <;> rfl

/-- The infinitesimal action of a root is locally nilpotent. -/
theorem exists_pow_rootLie_eq_zero (a : Root n 1) (w : W) :
    ∃ m : ℕ, (rootLie hρ a ^ m) w = 0 := by
  classical
  let P : ℕ → Submodule ℂ (ℂ → W) := fun D =>
    Submodule.span ℂ {c | ∃ k < D, ∃ v : W, c = fun t => t ^ k • v}
  have hmono : ∀ {D D' : ℕ}, D ≤ D' → P D ≤ P D' := fun h =>
    Submodule.span_mono fun c ⟨k, hk, v, hc⟩ => ⟨k, hk.trans_le h, v, hc⟩
  have hshift : ∀ D, ∀ c ∈ P (D + 1), (∀ s, (fun t => c (s + t)) ∈ regularMaps polyRing W) ∧
      (fun s => curveDeriv fun t => c (s + t)) ∈ P D := fun D c hc => by
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨k, hk, v, rfl⟩ := hc
      have hd : ∀ s, curveDeriv (fun t => (s + t) ^ k • v) = ((k : ℂ) * s ^ (k - 1)) • v :=
        fun s => curveDeriv_smul_vec
          (by simpa using HasDerivAt.fun_pow ((hasDerivAt_id (0 : ℂ)).const_add s) k) v
      refine ⟨fun s => smul_vec_mem_regularMaps
        (polyRing.pow_mem (polyRing.add_mem (polyRing.algebraMap_mem s) id_mem_polyRing) k) v, ?_⟩
      simp only [hd]
      rcases k.eq_zero_or_pos with rfl | hk'
      · convert (P D).zero_mem using 1
        funext s
        simp
      · refine Submodule.subset_span ⟨k - 1, by omega, (k : ℂ) • v, funext fun s => ?_⟩
        rw [smul_smul, mul_comm]
    | zero =>
      refine ⟨fun s => Submodule.zero_mem _, ?_⟩
      convert (P D).zero_mem using 1
      funext s
      simp
    | add c c' _ _ hc hc' =>
      refine ⟨fun s => add_mem (hc.1 s) (hc'.1 s), ?_⟩
      convert add_mem hc.2 hc'.2 using 1
      funext s
      exact curveDeriv_add (hc.1 s) (hc'.1 s)
    | smul r c _ hc =>
      refine ⟨fun s => Submodule.smul_mem _ r (hc.1 s), ?_⟩
      convert (P D).smul_mem r hc.2 using 1
      funext s
      exact curveDeriv_smul r (hc.1 s)
  obtain ⟨D, hD⟩ : ∃ D, (fun t => ρ (rootSubgroup a t) w) ∈ P D := by
    refine regularMaps_induction (P := fun c => ∃ D, c ∈ P D) (orbit_mem_regularMaps hρ a w)
      (fun b hb v => ?_) fun c c' ⟨D, hc⟩ ⟨D', hc'⟩ =>
        ⟨max D D', add_mem (hmono (le_max_left D D') hc) (hmono (le_max_right D D') hc')⟩
    rw [polyRing, Algebra.adjoin_singleton_eq_range_aeval] at hb
    obtain ⟨q, rfl⟩ := hb
    refine ⟨q.natDegree + 1, ?_⟩
    have : (fun t => Polynomial.aeval (fun s : ℂ => s) q t • v) =
        ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k • fun t : ℂ => t ^ k • v := by
      funext t
      rw [Polynomial.aeval_pi_apply₂, Polynomial.aeval_eq_sum_range, Finset.sum_smul,
        Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by simp [smul_smul]
    show (fun t => Polynomial.aeval (fun s : ℂ => s) q t • v) ∈ P _
    rw [this]
    exact sum_mem fun k hk => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, Finset.mem_range.1 hk, v, rfl⟩)
  suffices key : ∀ (D : ℕ) (w : W),
      (fun t => ρ (rootSubgroup a t) w) ∈ P D → (rootLie hρ a ^ D) w = 0 from ⟨D, key D w hD⟩
  intro D
  induction D with
  | zero =>
    intro w hw
    have h0 : P 0 = ⊥ := by simp [P]
    rw [h0, Submodule.mem_bot] at hw
    simpa [rootSubgroup_zero] using congrFun hw 0
  | succ D ih =>
    intro w hw
    rw [pow_succ, Module.End.mul_apply]
    refine ih _ ?_
    convert (hshift D _ hw).2 using 1
    funext s
    rw [rootLie_eq, ← curveDeriv_linearMap (ρ (rootSubgroup a s)) (orbit_mem_regularMaps hρ a w)]
    congr 1
    funext t
    rw [rootSubgroup_add, map_mul, Module.End.mul_apply]

/-- Every vector is killed by all long words in the infinitesimal action. -/
theorem exists_mem_filtration_rootLie (w : W) :
    ∃ j, w ∈ annihilatedFiltration (rootLie hρ) Set.univ j := by
  refine exists_mem_annihilatedFiltration (ht := fun a : Root n 1 => (a.col : ℕ) - a.row)
    (fun a b => ?_) (exists_pow_rootLie_eq_zero hρ) w
  rw [rootLie_commutator]
  refine sub_mem ?_ ?_ <;> split_ifs with h <;>
    first
    | exact Submodule.zero_mem _
    | refine Submodule.subset_span ⟨_, ?_, rfl⟩
      have h₁ := Fin.lt_def.1 a.row_lt_col
      have h₂ := Fin.lt_def.1 b.row_lt_col
      have h₃ := congrArg (Fin.val : Fin n → ℕ) h.2
      simp only [Root.comp, Set.mem_ofPred_eq]
      omega

/-- The infinitesimal action on the functions of triples. -/
theorem rootLie_functionRep (a : Root n 1) (f : functions n) :
    rootLie (isRationalRep_functionRep (n := n)) a f = rootDerivation a f := by
  refine Subtype.ext ?_
  rw [rootLie_eq]
  exact (curveDeriv_linearMap (functions n).val.toLinearMap
    (orbit_mem_regularMaps isRationalRep_functionRep a f)).symm

/-- The infinitesimal action on a semilinear module. -/
theorem rootLie_smul [Module (functions n) W] [IsScalarTower ℂ (functions n) W]
    (hsmul : ∀ h (f : functions n) w, ρ h (f • w) = functionRep n h f • ρ h w) (a : Root n 1)
    (f : functions n) (w : W) :
    rootLie hρ a (f • w) = rootDerivation a f • w + f • rootLie hρ a w := by
  rw [← rootLie_functionRep]
  exact congrFun (BorelSpace.lie_bilinear (S := trivialSpace n) isRationalRep_functionRep hρ
    (LinearMap.mk₂ ℂ (fun (g : functions n) (v : W) => g • v) (fun g g' v => add_smul g g' v)
      (fun c g v => smul_assoc c g v) (fun g v v' => smul_add g v v')
      fun c g v => smul_comm g c v) hsmul a
    (const_mem_regularMaps f) (const_mem_regularMaps w)) ()

end OblomkovRozansky

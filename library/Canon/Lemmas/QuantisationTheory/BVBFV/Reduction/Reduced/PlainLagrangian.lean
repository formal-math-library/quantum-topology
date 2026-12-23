/-
Fibre integrals over the Lagrangian subspaces that are the same for every component.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.FormalState
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LagrangianUnique
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.SplittingKernel
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Lagrangian subspaces that are the same for every component

A Lagrangian subspace made of one subspace of the coefficients of the `A`-fields and one of those of
the `B`-fields, the same for every component, is spanned by the lines of a splitting.  So the fibre
integral of a state over it is the state of a reduced space.

## Main definitions

* `QuantisationTheory.BVBFV.Splitting.lagrangian`: the two subspaces for the lines of a splitting.

## Main results

* `QuantisationTheory.BVBFV.exists_splitting_of_lines`: every such Lagrangian subspace on which the
  action is nondegenerate comes from a splitting.
* `QuantisationTheory.BVBFV.exists_state_reducedSpace_eq`: the fibre integral of a state over it.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ}

/-- The two differentials are transposed. -/
theorem differentialA_dotProduct (a b : W.Res → ℝ) :
    differentialA W a ⬝ᵥ b = a ⬝ᵥ differentialB W b := by
  simp only [dotProduct, differentialA_apply, differentialB_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The coordinates in the smaller space are products with the dual images. -/
theorem projection_eq_dotProduct (a : W.Res → ℝ) (t : W'.Res) :
    projection M a t = a ⬝ᵥ M false t := projection_apply a t

/-- **A graded Lagrangian of the complement on which the action is nondegenerate** gives a
splitting. -/
theorem exists_splitting_of_complement (hM : IsResidualReduction W W' M)
    {A B : Submodule ℝ (W.Res → ℝ)} (hA : ∀ a ∈ A, ∀ p, degreePart W p a ∈ A)
    (hAM : ∀ a ∈ A, projection M a = 0) (hBM : ∀ b ∈ B, ∀ t, M true t ⬝ᵥ b = 0)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a ⬝ᵥ b = 0)
    (hmax : ∀ a, projection M a = 0 → (∀ b ∈ B, a ⬝ᵥ b = 0) → a ∈ A)
    (h₁ : ∀ a ∈ A, (∀ b ∈ B, differentialA W a ⬝ᵥ b = 0) → a = 0)
    (h₂ : ∀ b ∈ B, (∀ a ∈ A, differentialA W a ⬝ᵥ b = 0) → b = 0) :
    ∃ S : Splitting W W' M,
      Submodule.span ℝ (Set.range fun u => S.basis (Sum.inr (Sum.inl u))) = A ∧
      Submodule.span ℝ (Set.range fun u => S.dual (Sum.inr (Sum.inr u))) = B := by
  have hs : Submodule.span ℝ {a | a ∈ A ∧ ∃ p, IsHomogeneous W p a} = A :=
    le_antisymm (Submodule.span_le.2 fun a h => h.1) fun a ha => by
      rw [← sum_degreePart a]
      exact Submodule.sum_mem _ fun p _ =>
        Submodule.subset_span ⟨hA a ha p, p, isHomogeneous_degreePart p a⟩
  obtain ⟨J, hJs, hspan, hJ⟩ := exists_linearIndependent ℝ {a | a ∈ A ∧ ∃ p, IsHomogeneous W p a}
  have : Fintype J := hJ.setFinite.fintype
  let u : Basis J ℝ A := (Basis.span hJ).map
    (LinearEquiv.ofEq _ _ (by rw [Subtype.range_coe, hspan, hs]))
  have hu : ∀ j, (u j : W.Res → ℝ) = j := fun j => by simp [u, Basis.span_apply]
  let p : A →ₗ[ℝ] B →ₗ[ℝ] ℝ :=
    (dotProductBilin ℝ ℝ).compl₁₂ (differentialA W ∘ₗ A.subtype) B.subtype
  have : p.IsPerfPair := .of_injective
    ((injective_iff_map_eq_zero p).2 fun a ha => Subtype.ext (h₁ a a.2 fun b hb =>
      LinearMap.congr_fun ha ⟨b, hb⟩))
    ((injective_iff_map_eq_zero p.flip).2 fun b hb => Subtype.ext (h₂ b b.2 fun a ha =>
      LinearMap.congr_fun hb ⟨a, ha⟩))
  let w : Basis J ℝ B := u.dualBasis.map p.flip.toPerfPair.symm
  have hw : ∀ (a : A) j, differentialA W a.1 ⬝ᵥ (w j).1 = u.repr a j := fun a j => by
    have h := p.apply_toPerfPair_flip (u.coord j) a
    simp only [w, Basis.map_apply, Basis.coe_dualBasis]
    exact h
  let e : W'.Res ⊕ J ⊕ J → W.Res → ℝ :=
    Sum.elim (M true) (Sum.elim (fun j => u j) fun j => differentialA W (u j))
  let f : W'.Res ⊕ J ⊕ J → W.Res → ℝ :=
    Sum.elim (M false) (Sum.elim (fun j => differentialB W (w j)) fun j => w j)
  have hef : ∀ i j, e i ⬝ᵥ f j = if i = j then 1 else 0 := by
    rintro (t | j | j) (t' | j' | j')
    · simpa [e, f, dotProduct] using hM.2.1 t t'
    · simp only [e, f, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false]
      rw [← differentialA_dotProduct, differentialA_image_single hM, sum_dotProduct]
      exact Finset.sum_eq_zero fun v _ => by rw [smul_dotProduct, hBM _ (w j').2, smul_zero]
    · exact hBM _ (w j').2 t
    · exact (projection_eq_dotProduct _ _).symm.trans (congrFun (hAM _ (u j).2) t')
    · have h := hw (u j) j'
      rw [differentialA_dotProduct, Basis.repr_self, Finsupp.single_apply] at h
      simpa [e, f] using h
    · exact hAB _ (u j).2 _ (w j').2
    · refine (projection_eq_dotProduct _ _).symm.trans
        ((congrFun (projection_differentialA hM (u j).1) t').trans ?_)
      rw [hAM _ (u j).2, map_zero]
      rfl
    · simp only [e, f, Sum.elim_inr, Sum.elim_inl, Sum.inr.injEq, reduceCtorEq, if_false]
      rw [← differentialA_dotProduct, differentialA_differentialA, zero_dotProduct]
    · have h := hw (u j) j'
      rw [Basis.repr_self, Finsupp.single_apply] at h
      simpa [e, f] using h
  have hd : DualBases e fun i => (dotProductBilin ℝ ℝ).flip (f i) := by
    refine ⟨fun i => (hef i i).trans (if_pos rfl), fun i j h => (hef j i).trans (if_neg h.symm),
      fun {m₁ m₂} h => sub_eq_zero.1 ?_, fun _ => Set.toFinite _⟩
    have h0 : ∀ i, (m₁ - m₂) ⬝ᵥ f i = 0 := fun i => by
      rw [sub_dotProduct, sub_eq_zero]
      exact h i
    have hmem : m₁ - m₂ ∈ A := hmax _ (funext fun t =>
        (projection_eq_dotProduct _ _).trans (h0 (Sum.inl t))) fun b hb => by
      have hb' := congrArg Subtype.val (w.sum_repr ⟨b, hb⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at hb'
      rw [show b = _ from hb'.symm, dotProduct_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [SetLike.val_smul, dotProduct_smul, show _ ⬝ᵥ (w j).1 = 0 from h0 (Sum.inr (Sum.inr j)),
          smul_zero]
    have hr : u.repr ⟨_, hmem⟩ = 0 := Finsupp.ext fun j => by
      rw [← hw, differentialA_dotProduct]
      exact h0 (Sum.inr (Sum.inl j))
    exact congrArg Subtype.val (u.repr.map_eq_zero_iff.1 hr)
  have hb : ∀ i, hd.basis i = e i := congrFun hd.coe_basis
  have hc : ∀ i a, hd.basis.coord i a = a ⬝ᵥ f i := fun i a => rfl
  have hrange : ∀ {C : Submodule ℝ (W.Res → ℝ)} (v : Basis J ℝ C),
      Submodule.span ℝ (Set.range fun j => (v j).1) = C := fun {C} v => by
    rw [show (fun j => (v j).1) = C.subtype ∘ v from rfl, Set.range_comp, Submodule.span_image,
      v.span_eq, Submodule.map_subtype_top]
  choose d hdeg using fun j : J => (hJs j.2).2
  refine ⟨{ Index := J
            degree := d
            basis := hd.basis
            basis_inl := fun t => hb _
            coord_inl := fun t r => (hc _ _).trans (by simp [f])
            homogeneous := fun j => by
              rw [hb, show e (Sum.inr (Sum.inl j)) = j from hu j]; exact hdeg j
            differential_basis := fun j => by rw [hb, hb]; rfl }, ?_, ?_⟩
  · exact (congrArg (fun v => Submodule.span ℝ (Set.range v)) (funext fun j => hb _)).trans (hrange u)
  · refine (congrArg (fun v => Submodule.span ℝ (Set.range v)) (funext fun j => ?_)).trans (hrange w)
    exact funext fun r => (hc _ _).trans (by simp [f])

section Lines

variable {ι : Type} [Fintype ι]

/-- The pairing with a vector of one kind and component. -/
theorem coordinatePairing_componentVector_left (b : Bool) (i : ι) (a : W.Res → ℝ)
    (v : Bool × ι × W.Res → ℝ) :
    coordinatePairing n W.deg (componentVector b i a) v =
      (fun r => pairingSign n (W.deg r) * a r) ⬝ᵥ fun r => v (!b, i, r) := by
  rw [coordinatePairing, Finset.sum_eq_single i
    (fun j _ hj => Finset.sum_eq_zero fun r _ => by simp [componentVector_apply, hj])
    fun h => absurd (Finset.mem_univ i) h]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases b <;> simp [componentVector_apply, pairingSign, mul_assoc]

/-- The two parts of the subspace of the lines: the vectors of the complement among the `A`-fields,
and the duals of their differentials among the `B`-fields. -/
def Splitting.lagrangian (S : Splitting W W' M) : Bool → Submodule ℝ (W.Res → ℝ)
  | true => Submodule.span ℝ (Set.range fun u => S.basis (Sum.inr (Sum.inl u)))
  | false => Submodule.span ℝ (Set.range fun u => S.dual (Sum.inr (Sum.inr u)))

/-- **The lines of a splitting span a subspace that is the same for every component.** -/
theorem Splitting.mem_span_line_iff (S : Splitting W W' M) (v : Bool × ι × W.Res → ℝ) :
    v ∈ Submodule.span ℝ (Set.range (S.line (ι := ι))) ↔
      ∀ b i, (fun r => v (b, i, r)) ∈ S.lagrangian b := by
  set T := Submodule.span ℝ (Set.range (S.line (ι := ι)))
  refine ⟨fun hv b i => ?_, fun hv => ?_⟩
  · refine (Submodule.span_le (p := (S.lagrangian b).comap
      (LinearMap.funLeft ℝ ℝ fun r => (b, i, r)))).2 ?_ hv
    rintro _ ⟨⟨k, j, u⟩, rfl⟩
    show (fun r => S.line (k, j, u) (b, i, r)) ∈ S.lagrangian b
    by_cases h : b = k ∧ i = j
    · obtain ⟨rfl, rfl⟩ := h
      cases b <;> simp only [Splitting.line, componentVector_apply, and_self, if_true] <;>
        exact Submodule.subset_span (Set.mem_range_self u)
    · cases k <;> simp only [Splitting.line, componentVector_apply, h, if_false] <;>
        exact zero_mem _
  · have hv' : v = ∑ z : Bool × ι, componentVector z.1 z.2 fun r => v (z.1, z.2, r) := by
      funext y
      rw [Finset.sum_apply, Finset.sum_eq_single (y.1, y.2.1)
        (fun z _ hz => by
          rw [componentVector_apply, if_neg fun h => hz (Prod.ext h.1.symm h.2.symm)])
        fun h => absurd (Finset.mem_univ _) h]
      simp [componentVector_apply]
    have hmap : ∀ (b : Bool) (j : ι), S.lagrangian b ≤ T.comap (componentVector b j) := by
      rintro (_ | _) j <;> refine Submodule.span_le.2 ?_ <;> rintro _ ⟨u, rfl⟩
      exacts [Submodule.subset_span ⟨(false, j, u), rfl⟩, Submodule.subset_span ⟨(true, j, u), rfl⟩]
    rw [hv']
    exact Submodule.sum_mem _ fun z _ => hmap z.1 z.2 (hv z.1 z.2)

variable [DecidableEq ι]

/-- The action of a vector of `B`-fields of one component on any vector. -/
theorem actionValue_false_left (i : ι) (b : W.Res → ℝ) (v : Bool × ι × W.Res → ℝ) :
    actionValue W (componentVector false i b) v =
      differentialA W (fun s => actionSign n (W.deg s) * v (true, i, s)) ⬝ᵥ b := by
  simp only [actionValue, mul_assoc, ← Finset.mul_sum]
  rw [sum_componentVector_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm, differentialA_apply]
  refine congrArg (· * b r) ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ResidualSpace.actionCoefficient, mul_ite,
    mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
    fun h => absurd (Finset.mem_univ i) h]
  exact Finset.sum_congr rfl fun s _ => by rw [if_pos rfl, actionSign]; ring

/-- The action of any vector on a vector of `A`-fields of one component. -/
theorem actionValue_true_right (i : ι) (a : W.Res → ℝ) (v : Bool × ι × W.Res → ℝ) :
    actionValue W v (componentVector true i a) =
      differentialA W (fun s => actionSign n (W.deg s) * a s) ⬝ᵥ fun r => v (false, i, r) := by
  simp only [actionValue, mul_assoc, ← Finset.mul_sum, sum_componentVector_mul]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ResidualSpace.actionCoefficient, mul_ite,
    mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    fun h => absurd (Finset.mem_univ i) h]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm, differentialA_apply]
  exact congrArg (· * _) (Finset.sum_congr rfl fun s _ => by rw [if_pos rfl, actionSign]; ring)

/-- **The lines of a nondegenerate Lagrangian subspace that is the same for every component** are
those of a splitting. -/
theorem exists_splitting_of_lines [Nonempty ι] (hM : IsResidualReduction W W' M) {m : ℕ}
    {de : Fin m → ℤ} {e f : Fin m → Bool × ι × W.Res → ℝ}
    (hdeg : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0)
    (horth : ∀ r x, coordinatePairing n W.deg (e r) (componentMatrix ι M x) = 0 ∧
      coordinatePairing n W.deg (f r) (componentMatrix ι M x) = 0)
    (hdual : ∀ r s, coordinatePairing n W.deg (e r) (e s) = 0 ∧
      coordinatePairing n W.deg (e r) (f s) = if r = s then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range (componentMatrix ι M) ∪ Set.range e ∪ Set.range f) = ⊤)
    (hdet : (Matrix.of fun r s => actionValue W (e r) (e s)).det ≠ 0)
    {K : Bool → Submodule ℝ (W.Res → ℝ)}
    (hK : ∀ v, v ∈ Submodule.span ℝ (Set.range e) ↔ ∀ b i, (fun r => v (b, i, r)) ∈ K b) :
    ∃ S : Splitting W W' M, Submodule.span ℝ (Set.range (S.line (ι := ι))) =
      Submodule.span ℝ (Set.range e) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  set L := Submodule.span ℝ (Set.range e)
  have hcomp : ∀ {b a}, a ∈ K b → ∀ j, componentVector b j a ∈ L := fun {b a} ha j =>
    (hK _).2 fun b' j' => by
      by_cases h : b' = b ∧ j' = j
      · simpa [componentVector_apply, h, h.1 ▸ ha] using ha
      · simp only [componentVector_apply, h, if_false]
        exact (K b').zero_mem
  have hgraded : ∀ {b a}, a ∈ K b → ∀ g : ℕ → ℝ, (fun r => g (W.deg r) * a r) ∈ K b := by
    intro b a ha g
    let T : (Bool × ι × W.Res → ℝ) →ₗ[ℝ] Bool × ι × W.Res → ℝ := LinearMap.pi fun y =>
      g (if b then 1 - coordinateDegree W.deg y else coordinateDegree W.deg y + 2).toNat •
        LinearMap.proj y
    have hT : L ≤ L.comap T := Submodule.span_le.2 fun _ ⟨r, hr⟩ => by
      rw [SetLike.mem_coe, Submodule.mem_comap, ← hr, show T (e r) =
        g (if b then 1 - de r else de r + 2).toNat • e r from funext fun y => ?_]
      · exact L.smul_mem _ (Submodule.subset_span (Set.mem_range_self r))
      · by_cases hy : coordinateDegree W.deg y = de r
        · simp [T, hy]
        · simp [T, hdeg r y hy]
    have h := (hK _).1 (hT (hcomp ha i)) b i
    convert h using 2 with r
    cases b <;> simp [T, componentVector_apply, coordinateDegree]
  have hpair : ∀ {b a}, a ∈ K b → ∀ v : Bool × ι × W.Res → ℝ,
      ∃ w ∈ L, coordinatePairing n W.deg w v = a ⬝ᵥ fun r => v (!b, i, r) := fun {b a} ha v =>
    ⟨_, hcomp (hgraded ha (pairingSign n)) i, by
      rw [coordinatePairing_componentVector_left]
      exact Finset.sum_congr rfl fun r _ => by
        simp only [← mul_assoc, pairingSign_mul_self, one_mul]⟩
  have hlag := mem_lagrangian_iff horth hspan hdual
  have hiso : ∀ {v w}, v ∈ L → w ∈ L → coordinatePairing n W.deg v w = 0 := fun {v w} hv hw => by
    have h : L ≤ LinearMap.ker (pairingForm W.deg n v) := Submodule.span_le.2 fun _ ⟨r, hr⟩ =>
      hr ▸ LinearMap.mem_ker.2 (((hlag v).1 hv).2 r)
    exact LinearMap.mem_ker.1 (h hw)
  have hcoord : ∀ v ∈ L, ∃ c : Fin m → ℝ, ∑ r, c r • e r = v := fun v hv =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  have hrow : ∀ (b : Bool) t, (fun r => componentMatrix ι M (b, i, t) (b, i, r)) = M b t :=
    fun b t => funext fun r => by simp [componentMatrix]
  have hcv : ∀ (b : Bool) (a : W.Res → ℝ), (fun r => componentVector b i a (b, i, r)) = a :=
    fun b a => funext fun r => by simp [componentVector_apply]
  suffices h : ∃ S : Splitting W W' M,
      Submodule.span ℝ (Set.range fun u => S.basis (Sum.inr (Sum.inl u))) = K true ∧
      Submodule.span ℝ (Set.range fun u => S.dual (Sum.inr (Sum.inr u))) = K false by
    obtain ⟨S, h₁, h₂⟩ := h
    have h : S.lagrangian = K := funext fun b => by cases b; exacts [h₂, h₁]
    exact ⟨S, Submodule.ext fun v => (S.mem_span_line_iff v).trans (h ▸ (hK v).symm)⟩
  have hd : ∀ (g : ℕ → ℝ) (a b : W.Res → ℝ),
      differentialA W (fun r => g (W.deg r) * a r) ⬝ᵥ b =
        differentialA W a ⬝ᵥ fun r => g (W.deg r - 1) * b r := fun g a b => by
    refine Finset.sum_congr rfl fun r _ => ?_
    have h : differentialA W (fun r => g (W.deg r) * a r) r =
        g (W.deg r - 1) * differentialA W a r := by
      rw [differentialA_apply, differentialA_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : W.deg r = W.deg s + 1
      · rw [h, Nat.add_sub_cancel, mul_assoc]
      · simp [W.differential_eq_zero s r h]
    rw [h]
    ring
  refine exists_splitting_of_complement hM
    (fun a ha p => ?_) (fun a ha => funext fun t => ?_) (fun b hb t => ?_) (fun a ha b hb => ?_)
    (fun a ha hb => ?_) (fun a ha h => ?_) (fun b hb h => ?_)
  · convert hgraded ha fun q => if q = p then 1 else 0 using 1
    funext r
    rw [degreePart_apply]
    split_ifs <;> simp
  · obtain ⟨w, hw, h⟩ := hpair ha (componentMatrix ι M (false, i, t))
    rw [Bool.not_true, hrow] at h
    rw [projection_eq_dotProduct, ← h]
    exact ((hlag w).1 hw).1 _
  · obtain ⟨w, hw, h⟩ := hpair hb (componentMatrix ι M (true, i, t))
    rw [Bool.not_false, hrow] at h
    rw [dotProduct_comm, ← h]
    exact ((hlag w).1 hw).1 _
  · obtain ⟨w, hw, h⟩ := hpair ha (componentVector false i b)
    rw [Bool.not_true, hcv] at h
    rw [← h]
    exact hiso hw (hcomp hb i)
  · have h : componentVector true i (fun r => pairingSign n (W.deg r) * a r) ∈ L := by
      have hs : ∀ v, coordinatePairing n W.deg
          (componentVector true i fun r => pairingSign n (W.deg r) * a r) v =
          a ⬝ᵥ fun r => v (false, i, r) := fun v => by
        rw [coordinatePairing_componentVector_left]
        exact Finset.sum_congr rfl fun r _ => by
          simp only [← mul_assoc, pairingSign_mul_self, one_mul, Bool.not_true]
      refine (hlag _).2 ⟨fun ⟨b, j, t⟩ => ?_, fun r => ?_⟩
      · rw [hs]
        by_cases hb : b = false ∧ j = i
        · obtain ⟨rfl, rfl⟩ := hb
          rw [hrow, ← projection_eq_dotProduct, ‹projection M a = 0›]
          rfl
        · rw [show (fun r => componentMatrix ι M (b, j, t) (false, i, r)) = 0 from
            funext fun r => if_neg hb, dotProduct_zero]
      · rw [hs]
        exact hb _ ((hK _).1 (Submodule.subset_span (Set.mem_range_self r)) false i)
    have h' := hgraded ((hK _).1 h true i) (pairingSign n)
    convert h' using 1
    funext r
    simp [componentVector_apply, ← mul_assoc, pairingSign_mul_self]
  · obtain ⟨c, hc⟩ := hcoord _ (hcomp ha i)
    have h0 : (Matrix.of fun r s => actionValue W (e r) (e s)) *ᵥ c = 0 := funext fun r => by
      have h1 : ∑ s, c s * actionValue W (e r) (e s) =
          actionValue W (e r) (componentVector true i a) := by
        simp only [← hc, ← actionForm_apply, map_sum, map_smul, smul_eq_mul]
      rw [Matrix.mulVec, dotProduct]
      simp only [Matrix.of_apply, mul_comm _ (c _), h1]
      rw [actionValue_true_right, hd]
      exact h _ (hgraded ((hK _).1 (Submodule.subset_span (Set.mem_range_self r)) false i)
        fun q => actionSign n (q - 1))
    rw [← hcv true a, ← hc, Matrix.eq_zero_of_mulVec_eq_zero hdet h0]
    simp
    rfl
  · obtain ⟨c, hc⟩ := hcoord _ (hcomp hb i)
    have h0 : c ᵥ* (Matrix.of fun r s => actionValue W (e r) (e s)) = 0 := funext fun s => by
      have h1 : ∑ r, c r * actionValue W (e r) (e s) =
          actionValue W (componentVector false i b) (e s) := by
        simp only [← hc, ← actionForm_apply, map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply,
          LinearMap.smul_apply]
      rw [Matrix.vecMul, dotProduct]
      simp only [Matrix.of_apply, h1]
      rw [actionValue_false_left]
      exact h _ (hgraded ((hK _).1 (Submodule.subset_span (Set.mem_range_self s)) true i)
        (actionSign n))
    rw [← hcv false b, ← hc, Matrix.eq_zero_of_vecMul_eq_zero hdet h0]
    simp
    rfl

/-- **Every fibre integral of the state over a subspace that is the same for every component** is
the state of a reduced space. -/
theorem exists_state_reducedSpace_eq {V : Interaction n P.M ι} (hV : V.IsUnimodular)
    (hM : IsResidualReduction W W' M) {K : Bool → Submodule ℝ (W.Res → ℝ)}
    {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
    (hK : ∀ v, v ∈ L ↔ ∀ b i, (fun r => v (b, i, r)) ∈ K b)
    {Ψ : List (W'.gaugeData.variables ι).Point → StateRing} {κ : LaurentSeries ℂ}
    (h : IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L (W.state V) Ψ κ) :
    ∃ (K' : W.Res → W.Res → ℝ) (hK' : IsReducedKernel W W' M K'),
      Ψ = (reducedSpace hM hK').state V := by
  obtain ⟨S, hS⟩ : ∃ S : Splitting W W' M, Submodule.span ℝ (Set.range (S.line (ι := ι))) = L := by
    obtain ⟨m, de, e, f, σ, q, g, rfl, hdeg, horth, hdual, hspan, -, -, hqq, hdet, -, hg, hFg, -⟩ := h
    rcases isEmpty_or_nonempty ι with hι | hι
    · obtain ⟨S⟩ := exists_splitting hM
      exact ⟨S, Subsingleton.elim _ _⟩
    · have hq : (Matrix.of fun r s => actionValue W (e r) (e s)) = q := Matrix.ext fun r s =>
        actionValue_eq_exponent (fun r y => (hdeg r y).1) (fun r s => (hqq r s).2) hg hFg r s
      exact exists_splitting_of_lines hM (fun r y => (hdeg r y).1) horth hdual hspan (hq ▸ hdet) hK
  obtain ⟨κ', h'⟩ := S.exists_isFibreIntegral_state (ι := ι) hV hM
  have h0 : PowerSeries.coeff 0 (W.state V []) ≠ 0 := by
    have h := coeff_zero_feynmanState_residual V ([] : List (W.gaugeData.variables ι).Point)
      (by simp)
    rw [if_pos rfl] at h
    rw [show W.state V [] = feynmanState V W.gaugeData P.orientation P.boundaryOrientation [] by
      simp [ResidualSpace.state, mul, splits, exp, pow, BVBFV.one], h]
    exact one_ne_zero
  exact ⟨S.kernel, S.isReducedKernel_kernel hM,
    (isFibreIntegral_unique (state_mem_formalFunctionals V W) h0 h (hS ▸ h')).1⟩

end Lines

end QuantisationTheory.BVBFV

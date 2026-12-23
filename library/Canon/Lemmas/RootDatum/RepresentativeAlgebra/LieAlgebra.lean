import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.Frame
import Canon.Lemmas.RootDatum.HighestWeight.Operators
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Central
import Mathlib.Algebra.Category.Grp.Injective

/-!
# The Lie algebra of the group of a based root datum

The derivations of the operators and of the cocharacters are the whole Lie algebra. The operators
have a triangular decomposition, so a derivation of weight zero moves each simple root vector
along its own line; after subtracting a vector of the torus it centralises the operators.

## Main results

* `RootPairing.Base.FunctionRing.torusLie_mem_range_lieMap`: the Lie algebra of the torus.
* `RootPairing.Base.FunctionRing.lie_lieMap_e_f`: the brackets of `sl₂`.
* `RootPairing.Base.FunctionRing.range_lieMap`: the derivations of the operators are everything.
-/

noncomputable section

open Function HopfAlgebra

attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace RootPairing.Base

universe u

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type u} [Field k] {b : P.Base}

/-- Additive maps to a field of characteristic zero take arbitrary values on the simple roots. -/
theorem exists_addMonoidHom_root [CharZero k] (a : b.support → k) :
    ∃ l : X →+ k, ∀ i : b.support, l (P.root i) = a i := by
  classical
  let _ : DivisibleBy k ℤ :=
    { div := fun x n => x / (n : k)
      div_zero := fun x => by simp
      div_cancel := fun {n} x hn => by
        rw [zsmul_eq_mul, mul_div_cancel₀ x (Int.cast_ne_zero.2 hn)] }
  let φ : (b.support →₀ ℤ) →+ X :=
    (Finsupp.linearCombination ℤ fun i : b.support => P.root i).toAddMonoidHom
  have hφ : Injective φ :=
    LinearIndependent.finsuppLinearCombination_injective b.linearIndepOn_root
  let g : (b.support →₀ ℤ) →+ k := Finsupp.liftAddHom fun i => (zmultiplesHom k) (a i)
  obtain ⟨l, hl⟩ := (Module.Baer.of_divisible k).extension_property_addMonoidHom φ hφ g
  refine ⟨l, fun i => ?_⟩
  have h := DFunLike.congr_fun hl (Finsupp.single i 1)
  simpa [φ, g] using h

namespace WeightRep

variable [CharZero k] [Fintype ι] [P.IsReduced] {V : Type u} [AddCommGroup V] [Module k V]
  {ρ : WeightRep k b V}

omit [CharZero k] in
/-- The only brackets of the shift of a simple root are the multiples of its operator, also
modulo operators of shift zero. -/
theorem mem_span_e_of_mem_triangular {i : b.support} {g : Module.End k V}
    {T : Submodule k (Module.End k V)} (hT : T ≤ ρ.shift 0)
    (hg : g ∈ T ⊔ ρ.triangular) (hs : g ∈ ρ.shift (P.root i)) :
    g ∈ Submodule.span k {ρ.e i} := by
  classical
  set U : Submodule k (Module.End k V) := ⨆ (c : X) (_ : c ≠ P.root i), ρ.shift c
  have hU : ∀ c, c ≠ P.root i → ρ.shift c ≤ U := fun c hc =>
    le_iSup₂ (f := fun c (_ : c ≠ P.root i) => ρ.shift c) c hc
  have h0 : (0 : X) ≠ P.root i := (P.ne_zero i).symm
  have hle : T ⊔ ρ.triangular ≤ Submodule.span k {ρ.e i} ⊔ U := by
    refine sup_le ((hT.trans (hU 0 h0)).trans le_sup_right)
      (sup_le (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)) (Submodule.span_le.2 ?_))
    · rintro _ ⟨⟨j, w⟩, rfl⟩
      by_cases h : b.rootSum (j :: w) = P.root i
      · have hc := b.count_eq_of_rootSum_eq (v := j :: w) (w := [i]) (by simpa using h)
        have hh := congrArg (fun x => P.toLinearMap x b.flip.twoRho) h
        simp only [b.rootSum_height, b.toLinearMap_root_twoRho_flip i.2] at hh
        have hw : w = [] := List.eq_nil_of_length_eq_zero (by
          rw [List.length_cons] at hh
          push_cast at hh
          omega)
        subst hw
        have hji : j = i := by
          by_contra hne
          simpa [List.count_singleton, hne, Ne.symm hne] using hc j
        subst hji
        exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_right (hU _ h (ρ.raiseBracket_mem_shift j w))
    · rintro _ ⟨j, rfl⟩
      exact Submodule.mem_sup_right (hU 0 h0 (ρ.coweightOp_mem_shift j))
    · rintro _ ⟨⟨j, w⟩, rfl⟩
      have h := ρ.opposite.raiseBracket_mem_shift j w
      rw [shift_opposite] at h
      refine Submodule.mem_sup_right (hU _ (fun h' => ?_) h)
      have hh := congrArg (fun x => P.toLinearMap x b.flip.twoRho) h'
      simp only [map_neg, LinearMap.neg_apply, b.rootSum_height,
        b.toLinearMap_root_twoRho_flip i.2] at hh
      simp at hh
      omega
  obtain ⟨x, hx, c, hc, rfl⟩ := Submodule.mem_sup.1 (hle hg)
  have hxs : x ∈ ρ.shift (P.root i) :=
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (ρ.e_mem_shift i))) hx
  have hc0 : c = 0 := Submodule.disjoint_def.1 (ρ.iSupIndep_shift (P.root i)) c
    (by simpa using sub_mem hs hxs) hc
  rwa [hc0, add_zero]

end WeightRep

namespace FunctionRing

variable [CharZero k]

/-- The Lie algebra of the torus is spanned by the derivations of the cocharacters. -/
theorem torusLie_mem_range_lieMap [Module.Free ℤ X] [Module.Finite ℤ X] (l : X →+ k) :
    torusLie (torus k b) l ∈ LinearMap.range (lieMap k b).toLinearMap := by
  classical
  let e := Module.finBasis ℤ X
  let y := fun j => P.toLinearMap.flip.toPerfPair.symm (e.coord j)
  have hl : l = ∑ j, l (e j) • (Int.castAddHom k).comp (P.toLinearMap.flip (y j)).toAddMonoidHom :=
    AddMonoidHom.ext fun x => by
      have hy : ∀ j, P.toLinearMap.flip (y j) x = e.repr x j := fun j =>
        LinearMap.congr_fun (P.toLinearMap.flip.toPerfPair.apply_symm_apply (e.coord j)) x
      conv_lhs => rw [← e.sum_repr x, map_sum]
      simp only [AddMonoidHom.finsetSum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, zsmul_eq_mul, mul_comm]
      show _ = l (e j) * ((P.toLinearMap.flip (y j) x : ℤ) : k)
      rw [hy]
  rw [hl, ← torusLieHom_apply, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, torusLieHom_apply]
  exact Submodule.smul_mem _ _ ⟨_, lieMap_genY (y j)⟩

variable [Fintype ι] [P.IsReduced] [Module.Free ℤ X] [Module.Finite ℤ X]

open Classical in
/-- The brackets of `sl₂`. -/
theorem lie_lieMap_e_f (i j : b.support) :
    ⁅lieMap k b (FreeLieAlgebra.of k (Sum.inl i)),
      lieMap k b (FreeLieAlgebra.of k (Sum.inr (Sum.inl j)))⁆ =
      if i = j then torusLie (torus k b) (corootMap k P i) else 0 := by
  obtain ⟨M, hM, hinj⟩ := exists_faithful (k := k) (b := b)
  have hY : torusLie (torus k b) (corootMap k P i) =
      lieMap k b (FreeLieAlgebra.of k (Sum.inr (Sum.inr (P.coroot i)))) :=
    (lieMap_genY (b := b) (P.coroot i)).symm
  refine hinj ?_
  rw [LieHom.map_lie, lieAction_toComod hM, lieAction_toComod hM, Ring.lie_def]
  refine LinearMap.ext fun v => ?_
  show M.ρ (b.genE k i) (M.ρ (b.genF k j) v) - M.ρ (b.genF k j) (M.ρ (b.genE k i) v) = _
  rw [hM.comm_e_f, add_sub_cancel_left]
  split_ifs
  · rw [hY, lieAction_toComod hM]
    rfl
  · rw [map_zero, LinearMap.zero_apply]

omit [Fintype ι] [P.IsReduced] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- An element of weight `α` shifts the weights of a representation by `α`. -/
theorem lieAction_mem_weightVectors {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    {ξ : PointDerivation k (b.FunctionRing k)} {α : X}
    (hξ : ∀ l, ⁅torusLie (torus k b) l, ξ⁆ = l α • ξ) {μ : X} {v : M.V}
    (hv : v ∈ weightVectors M μ) :
    (toComod hM).lieAction ξ v ∈ weightVectors M (μ + α) := mem_weightVectors.2 fun y => by
  set l := (Int.castAddHom k).comp (P.toLinearMap.flip y).toAddMonoidHom with hl
  obtain ⟨A, hA⟩ : ∃ A : Module.End k M.V, A = (toComod hM).lieAction ξ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Module.End k M.V,
      T = (toComod hM).lieAction (torusLie (torus k b) l) := ⟨_, rfl⟩
  have hTy : T = M.ρ (b.genY k y) := by
    rw [hT, hl, ← lieMap_genY, lieAction_toComod hM]
    rfl
  have h1 : ⁅T, A⁆ = l α • A := by
    have h := congrArg (toComod hM).lieAction (hξ l)
    rw [LieHom.map_lie, map_smul, ← hA, ← hT] at h
    exact h
  have h2 := LinearMap.congr_fun h1 v
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    LinearMap.smul_apply, sub_eq_iff_eq_add, hTy, mem_weightVectors.1 hv y, map_smul,
    ← add_smul] at h2
  rw [← hA, h2, map_add, LinearMap.add_apply, Int.cast_add, add_comm]
  rfl

/-- A derivation of the weight of a simple root in the span of the operators is on the line of
its vector, and likewise for the negative of the root. -/
theorem exists_eq_smul_of_mem_range {η : PointDerivation k (b.FunctionRing k)} {i : b.support}
    (hη : η ∈ LinearMap.range (lieMap k b).toLinearMap) :
    ((∀ l, ⁅torusLie (torus k b) l, η⁆ = l (P.root i) • η) →
      ∃ a : k, η = a • lieMap k b (FreeLieAlgebra.of k (Sum.inl i))) ∧
    ((∀ l, ⁅torusLie (torus k b) l, η⁆ = l (-P.root i) • η) →
      ∃ a : k, η = a • lieMap k b (FreeLieAlgebra.of k (Sum.inr (Sum.inl i)))) := by
  obtain ⟨M, hM, hinj⟩ := exists_faithful (k := k) (b := b)
  set ρ := hM.toWeightRep
  obtain ⟨op, hop⟩ : ∃ op : PointDerivation k (b.FunctionRing k) →ₗ⁅k⁆ Module.End k M.V,
      op = (toComod hM).lieAction := ⟨_, rfl⟩
  let T : Submodule k (Module.End k M.V) :=
    LinearMap.range (op.toLinearMap ∘ₗ torusLieHom (torus k b))
  have hshift : ∀ {ξ : PointDerivation k (b.FunctionRing k)} {α : X},
      (∀ l, ⁅torusLie (torus k b) l, ξ⁆ = l α • ξ) → op ξ ∈ ρ.shift α := fun hξ μ x hx =>
    hop ▸ lieAction_mem_weightVectors hM hξ hx
  have hT0 : T ≤ ρ.shift 0 := by
    rintro _ ⟨m, rfl⟩
    refine hshift fun l => ?_
    rw [torusLieHom_apply, lie_torusLie_torusLie, map_zero, zero_smul]
  have hTshift : ∀ l d (φ : Module.End k M.V), φ ∈ ρ.shift d →
      ⁅op (torusLie (torus k b) l), φ⁆ = l d • φ := fun l d φ hφ => by
    refine ρ.hom_ext fun μ x hx => ?_
    have h1 : ∀ ν, ∀ w ∈ weightVectors M ν, op (torusLie (torus k b) l) w = l ν • w :=
      fun ν w hw => by
        have hz := mem_weightSpace_toComod hM hw
        rw [hop]
        exact @FDComod.lieAction_torusLie_of_mem k _ (b.FunctionRing k) _ _ X _ (torus k b)
          (toComod hM) ν w hz l
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      h1 _ _ (hφ μ x hx), h1 μ x hx, map_smul, LinearMap.smul_apply, ← sub_smul, map_add,
      add_sub_cancel_left]
  let D : Submodule k (Module.End k M.V) := T ⊔ ρ.triangular
  have hTtri : ∀ l, ∀ φ ∈ D, ⁅op (torusLie (torus k b) l), φ⁆ ∈ D := fun l => by
    have hle : D ≤ D.comap (LieModule.toEnd k (Module.End k M.V) (Module.End k M.V)
        (op (torusLie (torus k b) l))) := by
      refine sup_le ?_ (sup_le (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
        (Submodule.span_le.2 ?_))
      · intro φ hφ
        show ⁅op (torusLie (torus k b) l), φ⁆ ∈ D
        rw [hTshift l 0 φ (hT0 hφ), map_zero, zero_smul]
        exact D.zero_mem
      · rintro _ ⟨p, rfl⟩
        show ⁅op (torusLie (torus k b) l), _⁆ ∈ D
        rw [hTshift l _ _ (ρ.raiseBracket_mem_shift p.1 p.2)]
        exact D.smul_mem _ (Submodule.mem_sup_right (Submodule.mem_sup_left
          (Submodule.mem_sup_left (Submodule.subset_span ⟨p, rfl⟩))))
      · rintro _ ⟨j, rfl⟩
        show ⁅op (torusLie (torus k b) l), _⁆ ∈ D
        rw [hTshift l _ _ (ρ.coweightOp_mem_shift j), map_zero, zero_smul]
        exact D.zero_mem
      · rintro _ ⟨p, rfl⟩
        show ⁅op (torusLie (torus k b) l), _⁆ ∈ D
        have h := ρ.opposite.raiseBracket_mem_shift p.1 p.2
        rw [WeightRep.shift_opposite] at h
        rw [hTshift l _ _ h]
        exact D.smul_mem _ (Submodule.mem_sup_right (Submodule.mem_sup_right
          (Submodule.subset_span ⟨p, rfl⟩)))
    exact fun φ hφ => hle hφ
  have hgen : ∀ s, op (lieMap k b (FreeLieAlgebra.of k s)) =
      Sum.elim ρ.e (Sum.elim ρ.f fun y => M.ρ (b.genY k y)) s := fun s => by
    rw [hop, lieAction_toComod hM]
    rcases s with i | i | y <;> rfl
  have htri_e : ∀ j, ρ.e j ∈ ρ.triangular := fun j =>
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨(j, []), rfl⟩))
  have htri_f : ∀ j, ρ.f j ∈ ρ.triangular := fun j =>
    Submodule.mem_sup_right (Submodule.subset_span ⟨(j, []), rfl⟩)
  have hbr : ∀ x, ∀ φ ∈ D, ⁅op (lieMap k b x), φ⁆ ∈ D := by
    intro x
    induction x using freeLie_induction (b := b) with
    | hof s =>
      rcases s with j | j | y
      · intro φ hφ
        obtain ⟨t, ht, τ, hτ, rfl⟩ := Submodule.mem_sup.1 hφ
        rw [lie_add, hgen]
        refine D.add_mem ?_ (Submodule.mem_sup_right (ρ.lie_e_mem_triangular j hτ))
        obtain ⟨l, rfl⟩ := ht
        show ⁅ρ.e j, op (torusLie (torus k b) l)⁆ ∈ D
        rw [← lie_skew, hTshift l _ _ (ρ.e_mem_shift j)]
        exact D.neg_mem (D.smul_mem _ (Submodule.mem_sup_right (htri_e j)))
      · intro φ hφ
        obtain ⟨t, ht, τ, hτ, rfl⟩ := Submodule.mem_sup.1 hφ
        rw [lie_add, hgen]
        refine D.add_mem ?_ (Submodule.mem_sup_right (ρ.lie_f_mem_triangular j hτ))
        obtain ⟨l, rfl⟩ := ht
        show ⁅ρ.f j, op (torusLie (torus k b) l)⁆ ∈ D
        rw [← lie_skew, hTshift l _ _ (ρ.f_mem_shift j)]
        exact D.neg_mem (D.smul_mem _ (Submodule.mem_sup_right (htri_f j)))
      · rw [lieMap_genY]
        exact hTtri _
    | h0 => intro φ _; rw [map_zero, map_zero, zero_lie]; exact D.zero_mem
    | hadd x y hx hy => intro φ hφ; rw [map_add, map_add, add_lie]; exact D.add_mem (hx φ hφ) (hy φ hφ)
    | hsmul c x hx => intro φ hφ; rw [map_smul, map_smul, smul_lie]; exact D.smul_mem c (hx φ hφ)
    | hlie x y hx hy =>
      intro φ hφ
      rw [LieHom.map_lie, LieHom.map_lie, lie_lie]
      exact D.sub_mem (hx _ (hy φ hφ)) (hy _ (hx φ hφ))
  have hmem : ∀ x, op (lieMap k b x) ∈ D := by
    intro x
    induction x using freeLie_induction (b := b) with
    | hof s =>
      rcases s with j | j | y
      · rw [hgen]; exact Submodule.mem_sup_right (htri_e j)
      · rw [hgen]; exact Submodule.mem_sup_right (htri_f j)
      · rw [lieMap_genY]
        exact Submodule.mem_sup_left ⟨_, rfl⟩
    | h0 => rw [map_zero, map_zero]; exact D.zero_mem
    | hadd x y hx hy => rw [map_add, map_add]; exact D.add_mem hx hy
    | hsmul c x hx => rw [map_smul, map_smul]; exact D.smul_mem c hx
    | hlie x y hx hy => rw [LieHom.map_lie, LieHom.map_lie]; exact hbr x _ hy
  obtain ⟨x, rfl⟩ := hη
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      (WeightRep.mem_span_e_of_mem_triangular hT0 (hmem x) (hshift h))
    refine ⟨a, hinj ?_⟩
    rw [← hop, map_smul, hgen]
    exact ha.symm
  · have hs := hshift h
    rw [← WeightRep.shift_opposite] at hs
    have hT0' : T ≤ ρ.opposite.shift 0 := by rwa [WeightRep.shift_opposite, neg_zero]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      (WeightRep.mem_span_e_of_mem_triangular (ρ := ρ.opposite) hT0'
        (by rw [WeightRep.triangular_opposite]; exact hmem x) hs)
    refine ⟨a, hinj ?_⟩
    rw [← hop, map_smul, hgen]
    exact ha.symm

/-- **The Lie algebra of the group is the span of the derivations of the operators.** -/
theorem range_lieMap : LinearMap.range (lieMap k b).toLinearMap = ⊤ := by
  classical
  refine Submodule.eq_top_iff'.2 fun ξ => ?_
  set W := LinearMap.range (lieMap k b).toLinearMap
  obtain ⟨g, hg, rfl⟩ := exists_finsupp_torusWeight (torus k b) ξ
  refine Submodule.sum_mem _ fun χ _ => ?_
  by_cases hχ : χ = 0
  · subst hχ
    set ζ := g 0
    have hζ : ∀ l, ⁅torusLie (torus k b) l, ζ⁆ = 0 := fun l => by
      rw [hg 0 l, map_zero, zero_smul]
    have hwt : ∀ s l, ⁅torusLie (torus k b) l, ⁅ζ, lieMap k b (FreeLieAlgebra.of k s)⁆⁆ =
        l (genWeight P s) • ⁅ζ, lieMap k b (FreeLieAlgebra.of k s)⁆ := fun s l => by
      rw [leibniz_lie, hζ, zero_lie, zero_add, lie_torusLie_lieMap, lie_smul]
    choose a ha using fun i : b.support => (exists_eq_smul_of_mem_range (i := i)
      (lie_mem_range_lieMap ζ (LinearMap.mem_range_self _ _))).1 (hwt (Sum.inl i))
    choose c hc using fun i : b.support => (exists_eq_smul_of_mem_range (i := i)
      (lie_mem_range_lieMap ζ (LinearMap.mem_range_self _ _))).2 (hwt (Sum.inr (Sum.inl i)))
    have hac : ∀ i, a i + c i = 0 := fun i => by
      have hne : torusLie (torus k b) (corootMap k P i) ≠ 0 := fun h => by
        have h0 : corootMap k P i = 0 := torusLieHom_injective (torus k b) torus_surjective
          (h.trans (map_zero (torusLieHom (torus k b))).symm)
        have h2 := DFunLike.congr_fun h0 (P.root i)
        rw [corootMap_apply, P.root_coroot'_eq_pairing, P.pairing_same] at h2
        simp at h2
      have h := leibniz_lie ζ (lieMap k b (FreeLieAlgebra.of k (Sum.inl i)))
        (lieMap k b (FreeLieAlgebra.of k (Sum.inr (Sum.inl i))))
      rw [lie_lieMap_e_f, if_pos rfl, ← lie_skew, hζ, neg_zero] at h
      have ha' := ha i
      have hc' := hc i
      rw [LieHom.coe_toLinearMap] at ha' hc'
      rw [ha', hc', smul_lie, lie_smul, lie_lieMap_e_f, if_pos rfl, ← add_smul] at h
      exact (smul_eq_zero.1 h.symm).resolve_right hne
    obtain ⟨L, hL⟩ := exists_addMonoidHom_root (b := b) a
    have hzero : ∀ s, ⁅ζ - torusLie (torus k b) L, lieMap k b (FreeLieAlgebra.of k s)⁆ = 0 := by
      intro s
      rw [sub_lie, lie_torusLie_lieMap]
      rcases s with i | i | y
      · rw [show genWeight P (Sum.inl i : b.support ⊕ b.support ⊕ Y) = P.root i from rfl, hL,
          sub_eq_zero]
        exact ha i
      · rw [show genWeight P (Sum.inr (Sum.inl i) : b.support ⊕ b.support ⊕ Y) = -P.root i from
          rfl, map_neg, hL, neg_smul, sub_neg_eq_add]
        refine (congrArg (· + _) (hc i)).trans ?_
        show c i • lieMap k b _ + a i • lieMap k b _ = 0
        rw [← add_smul, add_comm, hac, zero_smul]
      · rw [lieMap_genY, ← lie_skew, hζ, neg_zero]
        simp [genWeight]
    obtain ⟨L', hL'⟩ := exists_torusLie_eq hzero
    show ζ ∈ W
    rw [← sub_add_cancel ζ (torusLie (torus k b) L), hL']
    exact W.add_mem (torusLie_mem_range_lieMap L') (torusLie_mem_range_lieMap L)
  · obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) hχ
    rw [map_zero] at hl
    have h := lie_mem_range_lieMap (g χ) (torusLie_mem_range_lieMap (b := b) l)
    rw [← lie_skew, hg χ l] at h
    show g χ ∈ W
    rw [← inv_smul_smul₀ hl (g χ)]
    exact W.smul_mem _ (neg_mem_iff.1 h)

end FunctionRing

end RootPairing.Base

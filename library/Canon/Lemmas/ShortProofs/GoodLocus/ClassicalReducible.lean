/-
Complete reducibility of the representations of a connected reductive group.
-/
import Canon.Lemmas.Lie.WeightTriples
import Canon.Lemmas.QuantumGroup.Classical.LieSubalgebra
import Canon.Lemmas.QuantumGroup.ClassicalWeights
import Canon.Lemmas.QuantumGroup.HighestWeight.Integrable
import Canon.Lemmas.RootSystem.FiniteType
import Mathlib.Algebra.DirectSum.Module

/-!
# Complete reducibility

A finite-dimensional module of `U(𝔤)` spanned by vectors of weights in the lattice is a finite
family of `sl₂`-triples whose weights are stable under the simple reflections.  The Lie algebra
that the triples generate is semisimple, so Weyl's theorem gives a projection onto a stable
subspace that commutes with them, and its part of weight zero commutes with `U(𝔤)`.

## Main results

* `ShortProofs.GoodLocus.exists_isCompl_stable`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ShortProofs.GoodLocus

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.envelopingAlgebra

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V)

/-- The action of `e_i`. -/
abbrev opE (i : I) : Module.End ℂ V := ρ (ι G ℂ (lieAlgebra.e G ℂ i))

/-- The action of `f_i`. -/
abbrev opF (i : I) : Module.End ℂ V := ρ (ι G ℂ (lieAlgebra.f G ℂ i))

/-- The action of `h_μ`. -/
abbrev opH (μ : Λ →+ ℤ) : Module.End ℂ V := ρ (ι G ℂ (lieAlgebra.h G ℂ μ))

omit [FiniteDimensional ℂ V] in
/-- The commutator of `e_i` with `f_i` on a weight vector. -/
theorem opE_opF_apply (i : I) {x : Λ} {v : V} (hv : v ∈ weightSpace G ℂ ρ x) :
    opE ρ i (opF ρ i v) - opF ρ i (opE ρ i v) = (G.coroot i x : ℂ) • v := by
  rw [← mem_weightSpace.1 hv (G.coroot i), ← lieAlgebra.lie_e_f, ι_lie, map_sub, map_mul, map_mul,
    LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]

omit [FiniteDimensional ℂ V] in
/-- `e_i` commutes with `f_j` for `i ≠ j`. -/
theorem opE_opF_comm {i j : I} (hij : i ≠ j) : opE ρ i * opF ρ j = opF ρ j * opE ρ i := by
  rw [opE, opF, ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, ← ι_lie,
    lieAlgebra.lie_e_f_of_ne G ℂ hij]
  exact (congrArg ρ (map_zero (ιLinear G ℂ))).trans (map_zero ρ)

/-- A pair of operators with the commutators of `sl₂` moves a weight of nonnegative value across
the reflection. -/
theorem weightSpace_sub_ne_bot {E F : Module.End ℂ V} (c : Λ →+ ℤ) (α : Λ) (hcα : c α = 2)
    (hE : ∀ x, ∀ v ∈ weightSpace G ℂ ρ x, E v ∈ weightSpace G ℂ ρ (x + α))
    (hF : ∀ x, ∀ v ∈ weightSpace G ℂ ρ x, F v ∈ weightSpace G ℂ ρ (x - α))
    (hEF : ∀ x, ∀ v ∈ weightSpace G ℂ ρ x, E (F v) - F (E v) = (c x : ℂ) • v)
    {x : Λ} (hx : weightSpace G ℂ ρ x ≠ ⊥) {m : ℕ} (hm : c x = m) :
    weightSpace G ℂ ρ (x - (m : ℤ) • α) ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  have hEn : ∀ n : ℕ, (E ^ n) v ∈ weightSpace G ℂ ρ (x + (n : ℤ) • α) := fun n => by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_smul, one_smul, ← add_assoc]
      exact hE _ _ ih
  have hFn : ∀ n : ℕ, (F ^ n) v ∈ weightSpace G ℂ ρ (x - (n : ℤ) • α) := fun n => by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_smul, one_smul, ← sub_sub]
      exact hF _ _ ih
  -- the weights above `x` are finitely many
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (E ^ N) v = 0 := by
    by_contra hall
    push Not at hall
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => x + (n : ℤ) • α)
      (s := {y : Λ | weightSpace G ℂ ρ y ≠ ⊥}) (fun a b hab => ?_) (fun n h => hall n ?_)
      (WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace ρ))
    · have := congrArg c (add_left_cancel hab)
      simpa [hcα] using this
    · exact (Submodule.mem_bot ℂ).1 (h ▸ hEn n)
  refine (Submodule.ne_bot_iff _).2 ⟨(F ^ m) v, hFn m, fun h0 => hv0 ?_⟩
  let W : ℤ → Submodule ℂ V := fun n => ⨆ (y : Λ) (_ : c y = n), weightSpace G ℂ ρ y
  have hmem : ∀ y, ∀ w ∈ weightSpace G ℂ ρ y, w ∈ W (c y) := fun y w hw =>
    Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem rfl hw)
  refine QuantumGroup.WeightString.pow_apply_eq_zero_imp (E := E) (F := F) (W := W)
    (c := fun n => (n : ℂ)) ?_ ?_ ?_ (fun M b hb => ?_) N (hm ▸ hmem x v hv) hN h0
  · intro n w hw
    have : (⨆ (y : Λ) (_ : c y = n), weightSpace G ℂ ρ y) ≤ (W (n + 2)).comap E :=
      iSup₂_le fun y hy z hz => by
        simpa [hy, hcα] using hmem _ _ (hE y z hz)
    exact this hw
  · intro n w hw
    have : (⨆ (y : Λ) (_ : c y = n), weightSpace G ℂ ρ y) ≤ (W (n - 2)).comap F :=
      iSup₂_le fun y hy z hz => by
        simpa [hy, hcα] using hmem _ _ (hF y z hz)
    exact this hw
  · intro n w hw
    have : (⨆ (y : Λ) (_ : c y = n), weightSpace G ℂ ρ y) ≤
        LinearMap.eqLocus (E ∘ₗ F - F ∘ₗ E) ((n : ℂ) • LinearMap.id) :=
      iSup₂_le fun y hy z hz => by
        change E (F z) - F (E z) = (n : ℂ) • z
        rw [hEF y z hz, hy]
    exact this hw
  · have hsum : ∀ b : ℕ, ∑ s ∈ Finset.range (b + 1), ((((M : ℤ) - 2 * s : ℤ)) : ℂ) =
        ((b : ℂ) + 1) * ((M : ℂ) - b) := fun b => by
      induction b with
      | zero => simp
      | succ b ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [hsum]
    exact mul_ne_zero (Nat.cast_add_one_ne_zero b)
      (sub_ne_zero.2 (by exact_mod_cast hb.ne'))

/-- **The weights of a representation are stable under the simple reflections.** -/
theorem weightSpace_reflect_ne_bot (i : I) {x : Λ} (hx : weightSpace G ℂ ρ x ≠ ⊥) :
    weightSpace G ℂ ρ (x - G.coroot i x • G.root i) ≠ ⊥ := by
  have h2 : G.coroot i (G.root i) = 2 := by rw [G.coroot_root, G.cartan.cartan_diag]
  obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (G.coroot i x)
  · rw [hm]
    exact weightSpace_sub_ne_bot ρ (G.coroot i) (G.root i) h2
      (fun _ _ hv => ι_e_mem_weightSpace ρ i hv) (fun _ _ hv => ι_f_mem_weightSpace ρ i hv)
      (fun _ _ hv => opE_opF_apply ρ i hv) hx hm
  · have h := weightSpace_sub_ne_bot ρ (-G.coroot i) (-G.root i) (E := opF ρ i) (F := opE ρ i)
      (by rw [AddMonoidHom.neg_apply, map_neg, neg_neg, h2])
      (fun _ _ hv => by rw [← sub_eq_add_neg]; exact ι_f_mem_weightSpace ρ i hv)
      (fun _ _ hv => by rw [sub_neg_eq_add]; exact ι_e_mem_weightSpace ρ i hv)
      (fun y v hv => by
        rw [← neg_sub, opE_opF_apply ρ i hv, ← neg_smul, AddMonoidHom.neg_apply, Int.cast_neg])
      hx (m := m) (by rw [AddMonoidHom.neg_apply, hm, neg_neg])
    rwa [hm, neg_smul, ← smul_neg]

/-- The values of a weight on the coweights, over `ℂ`. -/
def coweightValues (x : Λ) : (Λ →+ ℤ) → ℂ := fun μ => (μ x : ℂ)

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- They are additive. -/
theorem coweightValues_add (x y : Λ) :
    coweightValues (x + y) = coweightValues x + coweightValues y :=
  funext fun μ => by simp [coweightValues]

variable (htop : ⨆ x : Λ, weightSpace G ℂ ρ x = ⊤)

include htop in
omit [FiniteDimensional ℂ V] in
/-- A joint eigenvalue of the Cartan operators is a weight. -/
theorem exists_weight_eq {l : (Λ →+ ℤ) → ℂ}
    (hl : ⨅ μ, Module.End.eigenspace (opH ρ μ) (l μ) ≠ ⊥) :
    ∃ x, weightSpace G ℂ ρ x ≠ ⊥ ∧ coweightValues x = l := by
  by_contra hall
  push Not at hall
  let wt : ((Λ →+ ℤ) → ℂ) → Submodule ℂ V := fun l => ⨅ μ, Module.End.eigenspace (opH ρ μ) (l μ)
  have hind : iSupIndep wt := iSupIndep.iInf (fun μ a => Module.End.eigenspace (opH ρ μ) a)
    fun μ => Module.End.eigenspaces_iSupIndep _
  refine hl (disjoint_top.1 ((hind l).mono_right ?_))
  rw [← htop]
  refine iSup_le fun x => ?_
  rcases eq_or_ne (weightSpace G ℂ ρ x) ⊥ with h | h
  · rw [h]; exact bot_le
  · exact le_iSup₂_of_le (f := fun j (_ : j ≠ l) => wt j) (coweightValues x) (hall x h) le_rfl

/-- The simple roots that act nontrivially. -/
abbrev Active : Type _ := {i : I // ∃ x, weightSpace G ℂ ρ x ≠ ⊥ ∧ G.coroot i x ≠ 0}

include htop in
omit [FiniteDimensional ℂ V] in
/-- The other simple roots act by zero. -/
theorem op_eq_zero_of_not_active {i : I}
    (hi : ¬ ∃ x, weightSpace G ℂ ρ x ≠ ⊥ ∧ G.coroot i x ≠ 0) : opE ρ i = 0 ∧ opF ρ i = 0 := by
  push Not at hi
  have h2 : G.coroot i (G.root i) = 2 := by rw [G.coroot_root, G.cartan.cartan_diag]
  have key : ∀ (T : Module.End ℂ V) (d : Λ), G.coroot i d ≠ 0 →
      (∀ x, ∀ v ∈ weightSpace G ℂ ρ x, T v ∈ weightSpace G ℂ ρ (x + d)) → T = 0 := by
    intro T d hd hT
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← htop]
    refine iSup_le fun x v hv => LinearMap.mem_ker.2 ?_
    by_contra hne
    have hv0 : v ≠ 0 := fun h => hne (by rw [h, map_zero])
    have h1 := hi x ((Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩)
    have h2 := hi (x + d) ((Submodule.ne_bot_iff _).2 ⟨T v, hT x v hv, hne⟩)
    rw [map_add, h1, zero_add] at h2
    exact hd h2
  refine ⟨key _ (G.root i) (by rw [h2]; norm_num) fun _ _ hv => ι_e_mem_weightSpace ρ i hv,
    key _ (-G.root i) (by rw [map_neg, h2]; norm_num) fun _ _ hv => ?_⟩
  rw [← sub_eq_add_neg]
  exact ι_f_mem_weightSpace ρ i hv

/-- The simple roots are independent over `ℂ`. -/
theorem linearIndependent_coweightValues_root :
    LinearIndependent ℂ fun i => coweightValues (G.root i) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun a ha => ?_
  have hdet : (G.cartan.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    rw [show (G.cartan.cartan.map (Int.cast : ℤ → ℂ)).det = ((G.cartan.cartan.det : ℤ) : ℂ) from
      (RingHom.map_det (Int.castRingHom ℂ) G.cartan.cartan).symm]
    refine Int.cast_ne_zero.2 ?_
    rw [← Matrix.det_transpose]
    exact Matrix.nondegenerate_iff_det_ne_zero.mp G.isFiniteType.nondegenerate_transpose
  refine congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun j => ?_))
  have h := congrFun ha (G.coroot j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coweightValues, Pi.zero_apply] at h
  rw [Pi.zero_apply, ← h, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.map_apply, G.coroot_root, mul_comm]

open Classical in
/-- The family of `sl₂`-triples of a representation. -/
def weightTriples : WeightTriples (Active ρ) ((Λ →+ ℤ) → ℂ) V where
  wt l := ⨅ μ, Module.End.eigenspace (opH ρ μ) (l μ)
  R := ((WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace ρ)).toFinset).image
    coweightValues
  α i := coweightValues (G.root i.1)
  χ i := LinearMap.proj (G.coroot i.1)
  e i := opE ρ i.1
  f i := opF ρ i.1
  iSup_wt := eq_top_iff.2 (htop ▸ iSup_le fun x => le_iSup_of_le (coweightValues x) le_rfl)
  indep := iSupIndep.iInf (fun μ a => Module.End.eigenspace (opH ρ μ) a)
    fun μ => Module.End.eigenspaces_iSupIndep _
  mem_R l hl := by
    obtain ⟨x, hx, rfl⟩ := exists_weight_eq ρ htop hl
    exact Finset.mem_image.2 ⟨x, Set.Finite.mem_toFinset _ |>.2 hx, rfl⟩
  linearIndependent := linearIndependent_coweightValues_root.comp _ Subtype.val_injective
  χ_root i := by simp [coweightValues, G.coroot_root, G.cartan.cartan_diag]
  real i r hr := by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hr
    simp [coweightValues]
  reflect i r hr := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
    refine Finset.mem_image.2 ⟨x - G.coroot i.1 x • G.root i.1, Set.Finite.mem_toFinset _ |>.2
      (weightSpace_reflect_ne_bot ρ i.1 (Set.Finite.mem_toFinset _ |>.1 hx)), ?_⟩
    funext μ
    simp [coweightValues]
  exists_χ_ne_zero i := by
    obtain ⟨x, hx, hne⟩ := i.2
    exact ⟨coweightValues x, Finset.mem_image.2 ⟨x, Set.Finite.mem_toFinset _ |>.2 hx, rfl⟩,
      by simpa [coweightValues] using hne⟩
  e_mem i l v hv := by
    by_cases h : v = 0
    · rw [h, map_zero]; exact zero_mem _
    obtain ⟨x, -, rfl⟩ := exists_weight_eq ρ htop ((Submodule.ne_bot_iff _).2 ⟨v, hv, h⟩)
    rw [← coweightValues_add]
    exact ι_e_mem_weightSpace ρ i.1 hv
  f_mem i l v hv := by
    by_cases h : v = 0
    · rw [h, map_zero]; exact zero_mem _
    obtain ⟨x, -, rfl⟩ := exists_weight_eq ρ htop ((Submodule.ne_bot_iff _).2 ⟨v, hv, h⟩)
    rw [show coweightValues x - coweightValues (G.root i.1) =
      coweightValues (x - G.root i.1) from funext fun μ => by simp [coweightValues]]
    exact ι_f_mem_weightSpace ρ i.1 hv
  comm_self i l v hv := by
    by_cases h : v = 0
    · simp [h]
    obtain ⟨x, -, rfl⟩ := exists_weight_eq ρ htop ((Submodule.ne_bot_iff _).2 ⟨v, hv, h⟩)
    exact opE_opF_apply ρ i.1 hv
  comm_ne i j hij := opE_opF_comm ρ fun h => hij (Subtype.ext h)

include htop in
/-- A projection onto a stable subspace that commutes with `e_i` and `f_i`. -/
theorem exists_proj_commute {W : Submodule ℂ V} (hW : ∀ a, ∀ w ∈ W, ρ a w ∈ W) :
    ∃ p : Module.End ℂ V, (∀ v, p v ∈ W) ∧ (∀ w ∈ W, p w = w) ∧
      ∀ i v, p (opE ρ i v) = opE ρ i (p v) ∧ p (opF ρ i v) = opF ρ i (p v) := by
  classical
  let D := weightTriples ρ htop
  have := D.isKilling
  let S : LieSubalgebra ℂ (Module.End ℂ V) :=
    { carrier := {x | ∀ v ∈ W, x v ∈ W}
      add_mem' := fun hx hy v hv => add_mem (hx v hv) (hy v hv)
      zero_mem' := fun v _ => zero_mem _
      smul_mem' := fun c x hx v hv => Submodule.smul_mem _ c (hx v hv)
      lie_mem' := fun {x y} hx hy v hv => sub_mem (hx _ (hy v hv)) (hy _ (hx v hv)) }
  have hle : D.algebra ≤ S := LieSubalgebra.lieSpan_le.mpr <| by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact hW _
  let W₀ : LieSubmodule ℂ D.algebra V :=
    { W with lie_mem := fun {x v} hv => hle x.2 v hv }
  obtain ⟨W₁, hW₁⟩ := LieAlgebra.IsKilling.exists_isCompl_lieSubmodule ℂ D.algebra W₀
  have hc : IsCompl W W₁.toSubmodule := (LieSubmodule.isCompl_toSubmodule (N := W₀)).2 hW₁
  let p : Module.End ℂ V := W.subtype ∘ₗ W.projectionOnto _ hc
  have hpid : ∀ x ∈ W, p x = x := fun x hx =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hc ⟨x, hx⟩)
  have hcomm : ∀ (g : D.algebra) v, p (g.1 v) = g.1 (p v) := by
    intro g v
    obtain ⟨a, ha, c, hc', rfl⟩ := Submodule.mem_sup.1
      (hc.sup_eq_top ▸ Submodule.mem_top : v ∈ W ⊔ W₁.toSubmodule)
    have hc0 : ∀ y ∈ W₁.toSubmodule, p y = 0 := fun y hy => by
      simp [p, Submodule.projectionOnto_apply_of_mem_right hc hy]
    have hgc : g.1 c ∈ W₁.toSubmodule := W₁.lie_mem (x := g) hc'
    rw [map_add, map_add, map_add, hpid a ha, hpid _ (hle g.2 a ha), hc0 c hc', hc0 _ hgc,
      add_zero, add_zero]
  refine ⟨p, fun v => Submodule.coe_mem _, hpid, fun i v => ?_⟩
  by_cases hi : ∃ x, weightSpace G ℂ ρ x ≠ ⊥ ∧ G.coroot i x ≠ 0
  · exact ⟨hcomm ⟨_, D.e_mem_algebra ⟨i, hi⟩⟩ v, hcomm ⟨_, D.f_mem_algebra ⟨i, hi⟩⟩ v⟩
  · obtain ⟨he, hf⟩ := op_eq_zero_of_not_active ρ htop hi
    simp [he, hf]

include htop in
omit [FiniteDimensional ℂ V] in
/-- The projections onto the weight spaces. -/
theorem exists_components : ∃ π : Λ → Module.End ℂ V, (∀ x v, π x v ∈ weightSpace G ℂ ρ x) ∧
    ∀ x y, ∀ v ∈ weightSpace G ℂ ρ y, (y = x → π x v = v) ∧ (y ≠ x → π x v = 0) := by
  classical
  have hint : DirectSum.IsInternal (weightSpace G ℂ ρ) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace ρ) htop
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace G ℂ ρ)) hint
  refine ⟨fun x => (weightSpace G ℂ ρ x).subtype ∘ₗ
    DirectSum.component ℂ Λ (fun y => weightSpace G ℂ ρ y) x ∘ₗ e.symm.toLinearMap,
    fun x v => Submodule.coe_mem _, fun x y v hv => ?_⟩
  have he : e.symm v = DirectSum.lof ℂ Λ (fun y => weightSpace G ℂ ρ y) y ⟨v, hv⟩ :=
    e.symm_apply_eq.2 (DirectSum.coeLinearMap_of (weightSpace G ℂ ρ) y ⟨v, hv⟩).symm
  constructor
  · rintro rfl
    simp [he]
  · intro hne
    simp [he, DirectSum.component.of, hne]

include htop in
/-- **Complete reducibility**: a stable subspace of a finite-dimensional representation of `G`
has a stable complement. -/
theorem exists_isCompl_stable {W : Submodule ℂ V} (hW : ∀ a, ∀ w ∈ W, ρ a w ∈ W) :
    ∃ W' : Submodule ℂ V, (∀ a, ∀ w ∈ W', ρ a w ∈ W') ∧ IsCompl W W' := by
  classical
  obtain ⟨p, hpW, hpid, hpc⟩ := exists_proj_commute ρ htop hW
  obtain ⟨π, hπmem, hπ⟩ := exists_components ρ htop
  let s := (WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace ρ)).toFinset
  let q : Module.End ℂ V := ∑ x ∈ s, π x ∘ₗ p ∘ₗ π x
  have hq : ∀ x, ∀ v ∈ weightSpace G ℂ ρ x, q v = π x (p v) := by
    intro x v hv
    by_cases hx : x ∈ s
    · simp only [q, LinearMap.sum_apply, LinearMap.comp_apply]
      rw [Finset.sum_eq_single x (fun y _ hy => by rw [(hπ y x v hv).2 hy.symm, map_zero, map_zero])
        (fun h => absurd hx h), (hπ x x v hv).1 rfl]
    · have h0 : v = 0 := by
        simp only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hx
        exact (Submodule.mem_bot ℂ).1 (hx ▸ hv)
      simp [h0]
  have hext : ∀ {f g : Module.End ℂ V}, (∀ x, ∀ v ∈ weightSpace G ℂ ρ x, f v = g v) → f = g :=
    fun h => LinearMap.ext fun v =>
      (iSup_le fun x w hw => h x w hw : (⨆ x, weightSpace G ℂ ρ x) ≤ LinearMap.eqLocus _ _)
        (htop ▸ Submodule.mem_top)
  -- an operator of degree `d` moves the components by `d`
  have hshift : ∀ (T : Module.End ℂ V) (d : Λ), (∀ v, p (T v) = T (p v)) →
      (∀ x, ∀ v ∈ weightSpace G ℂ ρ x, T v ∈ weightSpace G ℂ ρ (x + d)) → q * T = T * q := by
    intro T d hT hd
    refine hext fun x v hv => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, hq _ _ (hd x v hv), hq x v hv, hT]
    suffices h : π (x + d) ∘ₗ T = T ∘ₗ π x from LinearMap.congr_fun h (p v)
    refine hext fun y w hw => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [(hπ _ _ _ (hd y w hw)).1 rfl, (hπ y y w hw).1 rfl]
    · rw [(hπ _ _ _ (hd y w hw)).2 (fun h => hyx (add_right_cancel h)),
        (hπ x y w hw).2 hyx, map_zero]
  have hqH : ∀ μ, q * opH ρ μ = opH ρ μ * q := fun μ => hext fun x v hv => by
    rw [Module.End.mul_apply, Module.End.mul_apply, mem_weightSpace.1 hv μ, map_smul, hq x v hv,
      mem_weightSpace.1 (hπmem x _) μ]
  have hqE : ∀ i, q * opE ρ i = opE ρ i * q := fun i =>
    hshift _ (G.root i) (fun v => (hpc i v).1) fun _ _ hv => ι_e_mem_weightSpace ρ i hv
  have hqF : ∀ i, q * opF ρ i = opF ρ i * q := fun i =>
    hshift _ (-G.root i) (fun v => (hpc i v).2) fun _ _ hv => by
      rw [← sub_eq_add_neg]; exact ι_f_mem_weightSpace ρ i hv
  have hqW : ∀ v, q v ∈ W := fun v => by
    have : (⨆ x, weightSpace G ℂ ρ x) ≤ W.comap q := iSup_le fun x w hw => by
      rw [Submodule.mem_comap, hq x w hw]
      have hcomp : W ≤ W.comap (π x) := by
        refine (le_iSup_inf_weightSpace ρ htop W fun μ w hw => hW _ w hw).trans
          (iSup_le fun y z hz => ?_)
        rw [Submodule.mem_comap]
        by_cases hyx : y = x
        · rw [(hπ x y z hz.2).1 hyx]; exact hz.1
        · rw [(hπ x y z hz.2).2 hyx]; exact zero_mem _
      exact hcomp (hpW w)
    exact this (htop ▸ Submodule.mem_top)
  have hqid : ∀ w ∈ W, q w = w := fun w hw => by
    have : W ≤ LinearMap.eqLocus q LinearMap.id :=
      (le_iSup_inf_weightSpace ρ htop W fun μ w hw => hW _ w hw).trans (iSup_le fun y z hz => by
        change q z = z
        rw [hq y z hz.2, hpid z hz.1, (hπ y y z hz.2).1 rfl])
    exact this hw
  have hker : ∀ T : Module.End ℂ V, q * T = T * q → ∀ w ∈ LinearMap.ker q,
      T w ∈ LinearMap.ker q := fun T hT w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    have := LinearMap.congr_fun hT w
    rwa [Module.End.mul_apply, Module.End.mul_apply, hw, map_zero] at this
  refine ⟨LinearMap.ker q, fun a w hw => map_mem_of_generators ρ _ (fun μ => hker _ (hqH μ))
    (fun i => hker _ (hqE i)) (fun i => hker _ (hqF i)) a hw, ?_⟩
  have h := LinearMap.isCompl_of_proj (f := q.codRestrict W hqW)
    (fun w => Subtype.ext (hqid w w.2))
  rwa [LinearMap.ker_codRestrict] at h

end ShortProofs.GoodLocus

end

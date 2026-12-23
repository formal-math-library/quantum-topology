import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.ChartWeylAlgebra
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.IntermediateUniqueness
import Mathlib.Algebra.Ring.Ext
import Mathlib.Topology.UnitInterval

/-!
# The socle of the delta module of a coordinate subspace

On an affine open `U` with coordinates let `L` be the delta module of the common zero locus of
some of them and `ε` its generator. The coordinates act locally nilpotently on `L`, the vectors
they all kill are the multiples of `ε` by functions, whose annihilator is their ideal, and a
function regular modulo this ideal is injective on `L`. The intermediate extension of the
structure sheaf of an irreducible subvariety is this module on each chart in which the boundary of
the subvariety is invisible.

## Main results

* `LanglandsSatake.exists_deltaSocle`: the socle.
* `LanglandsSatake.injective_mulOn_smul_of_deltaEquiv`: regular functions are injective.
* `LanglandsSatake.nonempty_deltaEquiv_of_subset_coborder`: the intermediate extension on a chart.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace ClassicalLanglands
  SatakePackage.ClassicalLanglands Semipurity SatakePackage.Semipurity

namespace SatakePackage.LanglandsSatake

attribute [local instance] sectionsAlgebra opRing

attribute [local instance 2000] opModule

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

section Frame

variable {R : Type u} {D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)
  {x : Fin n → R} (hx : ∀ i j, Φ.der i (x j) = if i = j then 1 else 0) {S : Set (Fin n)}
  {L : Type u} [AddCommGroup L] [Module D L] {ε : L} (hgen : Submodule.span D {ε} = ⊤)
  (hkill : ∀ i ∈ S, Φ.coeff (x i) • ε = 0) (hop : ∀ i, i ∉ S → Φ.op i • ε = 0)

include hgen hkill in
/-- The coordinates act locally nilpotently. -/
theorem exists_pow_coeff_smul_eq_zero {i : Fin n} (hi : i ∈ S) (y : L) :
    ∃ a : ℕ, Φ.coeff (x i) ^ a • y = 0 := by
  have hle : ∀ {a b : ℕ} {z : L}, a ≤ b → Φ.coeff (x i ^ a) • z = 0 →
      Φ.coeff (x i ^ b) • z = 0 := fun {a b z} h ha => by
    rw [← Nat.sub_add_cancel h, pow_add, map_mul, mul_smul, ha, smul_zero]
  let N : AddSubgroup L :=
    { carrier := {y | ∃ a : ℕ, Φ.coeff (x i ^ a) • y = 0}
      zero_mem' := ⟨0, smul_zero _⟩
      add_mem' := by
        rintro y z ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, by rw [smul_add, hle (Nat.le_add_right a b) ha,
          hle (Nat.le_add_left b a) hb, add_zero]⟩
      neg_mem' := fun ⟨a, ha⟩ => ⟨a, by rw [smul_neg, ha, neg_zero]⟩ }
  have hεN : ε ∈ N := ⟨1, by rw [pow_one]; exact hkill i hi⟩
  obtain ⟨P, rfl⟩ := Submodule.mem_span_singleton.1 (hgen ▸ Submodule.mem_top (x := y))
  refine Exists.imp (fun a ha => by rwa [← map_pow]) (Φ.smul_mem_of_forall (N := N)
    (fun f z ⟨a, ha⟩ => ⟨a, ?_⟩) (fun j z ⟨a, ha⟩ => ⟨a + 1, ?_⟩) P hεN)
  · rw [smul_smul, ← map_mul, mul_comm, map_mul, mul_smul, ha, smul_zero]
  · have h := (op_smul_coeff_smul Φ j (x i ^ (a + 1)) rfl rfl z).trans (add_comm _ _)
    rw [hle (Nat.le_succ a) ha, smul_zero, Derivation.leibniz_pow, Nat.add_sub_cancel,
      smul_eq_mul, mul_comm (x i ^ a), ← smul_mul_assoc, map_mul Φ.coeff, mul_smul _ _ z, ha,
      smul_zero, add_zero] at h
    exact h.symm

variable {I : Submodule D D}

/-- The class of `1` in a cyclic quotient spans it. -/
theorem span_singleton_mk_one (φ : (D ⧸ I) ≃ₗ[D] L) :
    Submodule.span D {φ (Submodule.Quotient.mk 1)} = ⊤ := by
  refine eq_top_iff.2 fun z _ => Submodule.mem_span_singleton.2 ?_
  obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _ (φ.symm z)
  exact ⟨P, by rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, hP,
    φ.apply_symm_apply]⟩

/-- The relations of a cyclic quotient kill the class of `1`. -/
theorem smul_mk_one_eq_zero (φ : (D ⧸ I) ≃ₗ[D] L) {P : D} (hP : P ∈ I) :
    P • φ (Submodule.Quotient.mk 1) = 0 := by
  rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    (Submodule.Quotient.mk_eq_zero _).2 hP, map_zero]

variable {k : Type u} [Field k] [CharZero k] [Algebra k D]

include k hx hgen hkill hop in
/-- A vector killed by all the coordinates is a multiple of the generator by a function. -/
theorem exists_eq_coeff_smul {y : L} (hy : ∀ i ∈ S, Φ.coeff (x i) • y = 0) :
    ∃ a, y = Φ.coeff a • ε := by
  classical
  let : Module k L := Module.compHom L (algebraMap k D)
  have : IsScalarTower k D L := .of_algebraMap_smul fun _ _ => rfl
  let lift : D →ₐ[k] Module.End k L := Algebra.lsmul k k L
  let Q : Submodule k L := ⨆ i ∈ (Finset.univ : Finset S), LinearMap.range (lift (Φ.op i.1))
  let T : AddSubgroup L :=
    { carrier := {z | ∃ a, ∃ r ∈ Q, z = Φ.coeff a • ε + r}
      zero_mem' := ⟨0, 0, zero_mem Q, by rw [map_zero, zero_smul, add_zero]⟩
      add_mem' := by
        rintro _ _ ⟨a, r, hr, rfl⟩ ⟨b, r', hr', rfl⟩
        exact ⟨a + b, r + r', add_mem hr hr', by rw [map_add, add_smul]; abel⟩
      neg_mem' := by
        rintro _ ⟨a, r, hr, rfl⟩
        exact ⟨-a, -r, neg_mem hr, by rw [map_neg, neg_smul]; abel⟩ }
  have hQS : ∀ i ∈ S, ∀ z, Φ.op i • z ∈ Q := fun i hi z =>
    Submodule.mem_iSup_of_mem ⟨i, hi⟩ (Submodule.mem_iSup_of_mem (Finset.mem_univ _) ⟨z, rfl⟩)
  have hQT : ∀ r ∈ Q, r ∈ T := fun r hr => ⟨0, r, hr, by rw [map_zero, zero_smul, zero_add]⟩
  have hQ : ∀ i, Q ≤ Q.comap (lift (Φ.op i)) := fun i => iSup₂_le fun l _ => by
    rintro _ ⟨w, rfl⟩
    change Φ.op i • Φ.op l.1 • w ∈ Q
    rw [smul_smul, (Φ.op_commute i l.1).eq, mul_smul]
    exact hQS _ l.2 _
  have hstable : ∀ i, ∀ z ∈ T, Φ.op i • z ∈ T := by
    rintro i _ ⟨a, r, hr, rfl⟩
    rcases em (i ∈ S) with hi | hi
    · exact hQT _ (hQS i hi _)
    · exact ⟨Φ.der i a, Φ.op i • r, hQ i hr, by
        rw [smul_add, op_smul_coeff_smul Φ i a rfl rfl, hop i hi, smul_zero, add_zero]⟩
  let N : AddSubgroup L :=
    { carrier := {z | ∀ b, Φ.coeff b • z ∈ T}
      zero_mem' := fun b => by rw [smul_zero]; exact zero_mem T
      add_mem' := fun hz hw b => by rw [smul_add]; exact add_mem (hz b) (hw b)
      neg_mem' := fun hz b => by rw [smul_neg]; exact neg_mem (hz b) }
  have hεN : ε ∈ N := fun b => ⟨b, 0, zero_mem Q, (add_zero _).symm⟩
  have hall : y ∈ N := by
    obtain ⟨P, rfl⟩ := Submodule.mem_span_singleton.1 (hgen ▸ Submodule.mem_top (x := y))
    refine Φ.smul_mem_of_forall (N := N) (fun f z hz b => ?_) (fun i z hz b => ?_) P hεN
    · rw [smul_smul, ← map_mul]
      exact hz _
    · rw [← add_sub_cancel_left (Φ.coeff (Φ.der i b) • z) (Φ.coeff b • Φ.op i • z),
        ← op_smul_coeff_smul Φ i b rfl rfl]
      exact sub_mem (hstable i _ (hz b)) (hz _)
  obtain ⟨a, r, hr, hya⟩ := hall 1
  rw [map_one, one_smul] at hya
  have hder : ∀ i j : S, Φ.der i.1 (x j.1) = if i = j then 1 else 0 := fun i j =>
    (hx _ _).trans (if_congr Subtype.val_inj rfl rfl)
  have hc := WeylTorsion.isCompl_iInf_ker_iSup_range
    (x := fun i : S => lift (Φ.coeff (x i.1))) (d := fun i : S => lift (Φ.op i.1))
    (fun i => by
      rw [← map_mul, ← map_mul, ← map_sub, Φ.op_coeff, add_sub_cancel_left, hder, if_pos rfl,
        map_one, map_one])
    (fun i j hij => (show Commute (Φ.coeff (x i.1)) (Φ.op j.1) from
      (by rw [Φ.op_coeff, hder, if_neg (Ne.symm hij), map_zero, add_zero] :
        Φ.op j.1 * Φ.coeff (x i.1) = Φ.coeff (x i.1) * Φ.op j.1).symm).map lift)
    (fun i j => ((Commute.all (x i.1) (x j.1)).map Φ.coeff).map lift)
    (fun i j => (Φ.op_commute i.1 j.1).map lift)
    (fun i z => (exists_pow_coeff_smul_eq_zero Φ hgen hkill i.2 z).imp fun a ha => by
      rw [← map_pow]; exact ha)
    Finset.univ
  have hker : r ∈ ⨅ i ∈ (Finset.univ : Finset S), LinearMap.ker (lift (Φ.coeff (x i.1))) := by
    simp only [Submodule.mem_iInf]
    intro i _
    change Φ.coeff (x i.1) • r = 0
    rw [eq_sub_of_add_eq' hya.symm, smul_sub, hy _ i.2, smul_smul, ← map_mul, mul_comm, map_mul,
      mul_smul, hkill _ i.2, smul_zero, sub_zero]
  exact ⟨a, by rw [hya, Submodule.disjoint_def.1 hc.disjoint r hker hr, add_zero]⟩

include k hx in
/-- The socle of the quotient by the coordinates in `S` and the derivatives outside, given a
module in which some vector killed by these coordinates has their ideal as annihilator. -/
theorem frameSocle_of_model {μ : R →+* D} (hμ : Φ.coeff = μ) (φ : (D ⧸ I) ≃ₗ[D] L)
    (hIx : ∀ i ∈ S, μ (x i) ∈ I) (hIop : ∀ i, i ∉ S → Φ.op i ∈ I) {M : Type u} [AddCommGroup M]
    [Module D M] (ψ : (D ⧸ I) ≃ₗ[D] M) {v : M} (hv : ∀ i ∈ S, μ (x i) • v = 0)
    (hfree : ∀ a, μ a • v = 0 → a ∈ Ideal.span (x '' S)) :
    Submodule.span D {φ (Submodule.Quotient.mk 1)} = ⊤ ∧
      (∀ i ∈ S, ∀ y : L, ∃ a : ℕ, μ (x i) ^ a • y = 0) ∧
      (∀ a, μ a • φ (Submodule.Quotient.mk 1) = 0 ↔ a ∈ Ideal.span (x '' S)) ∧
      (∀ y : L, (∀ i ∈ S, μ (x i) • y = 0) → ∃ a, y = μ a • φ (Submodule.Quotient.mk 1)) ∧
      ∀ i, i ∉ S → ∀ a, Φ.op i • μ a • φ (Submodule.Quotient.mk 1) =
        μ (Φ.der i a) • φ (Submodule.Quotient.mk 1) := by
  subst hμ
  have hgen := span_singleton_mk_one φ
  have hkill := fun i hi => smul_mk_one_eq_zero φ (hIx i hi)
  have hop := fun i hi => smul_mk_one_eq_zero φ (hIop i hi)
  refine ⟨hgen, fun i hi => exists_pow_coeff_smul_eq_zero Φ hgen hkill hi,
    fun a => ⟨fun ha => hfree a ?_, fun ha => ?_⟩,
    fun y => exists_eq_coeff_smul (k := k) Φ hx hgen hkill hop,
    fun i hi a => by rw [op_smul_coeff_smul Φ i a rfl rfl, hop i hi, smul_zero, add_zero]⟩
  · obtain ⟨b, rfl⟩ := exists_eq_coeff_smul (k := k) Φ hx (span_singleton_mk_one ψ)
      (fun i hi => smul_mk_one_eq_zero ψ (hIx i hi))
      (fun i hi => smul_mk_one_eq_zero ψ (hIop i hi)) hv
    rw [smul_smul, ← map_mul, mul_comm, map_mul, mul_smul, ← map_smul ψ,
      φ.map_eq_zero_iff.1 ((map_smul φ _ _).trans ha), map_zero, smul_zero]
  · induction ha using Submodule.span_induction with
    | mem z hz => obtain ⟨i, hi, rfl⟩ := hz; exact hkill i hi
    | zero => rw [map_zero, zero_smul]
    | add z w _ _ hz hw => rw [map_add, add_smul, hz, hw, add_zero]
    | smul b z _ hz => rw [smul_eq_mul, map_mul, mul_smul, hz, smul_zero]

omit [Field k] [CharZero k] [Algebra k D] in
/-- An element regular modulo the ideal of the coordinates is injective on a module with their
socle. -/
theorem injective_smul_of_socle {μ : R →+* D} {ε : L}
    (hnil : ∀ i ∈ S, ∀ y : L, ∃ a : ℕ, μ (x i) ^ a • y = 0)
    (hann : ∀ a, μ a • ε = 0 ↔ a ∈ Ideal.span (x '' S))
    (hker : ∀ y : L, (∀ i ∈ S, μ (x i) • y = 0) → ∃ a, y = μ a • ε) {f : R}
    (hf : IsSMulRegular (R ⧸ Ideal.span (x '' S)) f) : Function.Injective fun y : L => μ f • y := by
  let : Module R L := Module.compHom L μ
  have heq : x '' S = Set.range fun i : S => x i.1 := Set.image_eq_range _ _
  have h : CoordinateSocle (fun i : S => x i.1) ε :=
    ⟨fun i y => (hnil i.1 i.2 y).imp fun a ha => by
        change μ (x i.1 ^ a) • y = 0
        rwa [map_pow],
      fun a => (hann a).trans (by rw [heq]),
      fun y hy => hker y fun i hi => hy ⟨i, hi⟩⟩
  exact h.isSMulRegular (heq ▸ hf)

end Frame

/-- `frameSocle_of_model` for a frame over another ring structure with the same semiring. -/
theorem frameSocle_of_semiring (k : Type u) [Field k] [CharZero k] {R D : Type u} [CommRing R]
    {n : ℕ} {r : Ring D} (Φ : DifferentialFrame R D n) {op : Fin n → D} (hop : Φ.op = op)
    {δ : Fin n → R → R} (hδ : ∀ i, ⇑(Φ.der i) = δ i) {c : R → D} (hc : ⇑Φ.coeff = c)
    [s : Ring D] [Algebra k D] (h : r.toSemiring = s.toSemiring) {x : Fin n → R}
    (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0) {S : Set (Fin n)} {L : Type u}
    [AddCommGroup L] [Module D L] {I : Submodule D D} {μ : R →+* D} (hμ : ∀ a, c a = μ a)
    (φ : (D ⧸ I) ≃ₗ[D] L) (hIx : ∀ i ∈ S, μ (x i) ∈ I) (hIop : ∀ i, i ∉ S → op i ∈ I)
    {M : Type u} [AddCommGroup M] [Module D M] (ψ : (D ⧸ I) ≃ₗ[D] M) {v : M}
    (hv : ∀ i ∈ S, μ (x i) • v = 0) (hfree : ∀ a, μ a • v = 0 → a ∈ Ideal.span (x '' S)) :
    Submodule.span D {φ (Submodule.Quotient.mk 1)} = ⊤ ∧
      (∀ i ∈ S, ∀ y : L, ∃ a : ℕ, μ (x i) ^ a • y = 0) ∧
      (∀ a, μ a • φ (Submodule.Quotient.mk 1) = 0 ↔ a ∈ Ideal.span (x '' S)) ∧
      (∀ y : L, (∀ i ∈ S, μ (x i) • y = 0) → ∃ a, y = μ a • φ (Submodule.Quotient.mk 1)) ∧
      ∀ i, i ∉ S → ∀ a, op i • μ a • φ (Submodule.Quotient.mk 1) =
        μ (δ i a) • φ (Submodule.Quotient.mk 1) := by
  obtain rfl := Ring.toSemiring_injective h
  subst hop hc
  obtain rfl : (fun i => ⇑(Φ.der i)) = δ := funext hδ
  exact frameSocle_of_model (k := k) Φ hx (RingHom.ext hμ) φ hIx hIop ψ hv hfree

/-- A linear equivalence followed by an invertible map with the laws of a linear one. -/
theorem nonempty_linearEquiv_of_inverse {K E : Type*} [CommSemiring K] [Semiring E] [Algebra K E]
    {D : Subalgebra K E} {A B C : Type*} [AddCommGroup A] [Module D A] [AddCommGroup B] [Module D B]
    [AddCommGroup C] [Module D C] (e : A ≃ₗ[D] B) {u : B → C} (hadd : ∀ x y, u (x + y) = u x + u y)
    (hsmul : ∀ (r : D) x, u (r • x) = r • u x) {v : C → B} (hvu : ∀ x, v (u x) = x)
    (huv : ∀ x, u (v x) = x) : Nonempty (A ≃ₗ[D] C) :=
  ⟨e.trans
    { toFun := u
      map_add' := hadd
      map_smul' := hsmul
      invFun := v
      left_inv := hvu
      right_inv := huv }⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n)) {S : Set (Fin n)} {L : Type u} [AddCommGroup L]
  [Module (differentialOperatorsOn X U) L]

variable [Smooth X.hom]

set_option maxHeartbeats 400000 in
-- Modules over the ring of operators are slow to unify.
/-- In a chart off the boundary the direct image of the functions of an immersed smooth scheme
is the delta module. -/
theorem exists_deltaEquiv_pushforward {Z : Over (Spec (CommRingCat.of k))} (f : Z ⟶ X)
    [Smooth Z.hom] [IsImmersion f.left] (hUW : U ≤ f.left.coborderRange)
    (hS : ∀ y ∈ U, y ∈ Set.range f.left ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i)) :
    ∃ g : sectionsModule Z (structureModule Z) (f.left ⁻¹ᵁ U) →+ dSections
        ((pushforwardModules f).obj
          ((transferBimoduleLeft f).sheafTensorOnSheaves.obj (structureModule Z))) U,
      Function.Injective g ∧
      (∀ a l, mulOn X U a • g l =
        g (mulOn Z (f.left ⁻¹ᵁ U) (preimageSections f U a) • l)) ∧
      RingHom.ker (preimageSections f U) = Ideal.span (c.coord '' S) ∧
      Nonempty ((differentialOperatorsOn X U ⧸ deltaRelations hU c S)
        ≃ₗ[differentialOperatorsOn X U] dSections ((pushforwardModules f).obj
          ((transferBimoduleLeft f).sheafTensorOnSheaves.obj (structureModule Z))) U) := by
  have : IsReduced Z.left := isReduced_of_smooth Z.hom
  obtain ⟨r, d, ε, hε⟩ := exists_sum_equiv S
  let σ : Fin n ≃ Fin (r + d) := ε.symm.trans finSumFinEquiv
  have hσ : σ '' S = Set.range (Fin.natAdd r) := by
    ext i
    refine ⟨fun ⟨l, hl, hli⟩ => ?_, fun ⟨j, hj⟩ => ⟨ε (.inr j), (hε _).2 ⟨j, rfl⟩, ?_⟩⟩
    · obtain ⟨j, rfl⟩ := (hε l).1 hl
      exact ⟨j, by simpa [σ] using hli⟩
    · simpa [σ] using hj
  have hcoord : c.coord '' S = Set.range fun j => (c.reindex ε.symm).coord (.inr j) := by
    ext a
    simp only [CoordinateSystem.reindex_coord, Equiv.symm_symm]
    exact ⟨fun ⟨i, hi, ha⟩ => ((hε i).1 hi).imp fun j hj => (congrArg c.coord hj).trans ha,
      fun ⟨j, hj⟩ => ⟨_, (hε _).2 ⟨j, rfl⟩, hj⟩⟩
  have hrange : ∀ y ∈ U, y ∈ Set.range f.left ↔
      ∀ j, y ∉ X.left.basicOpen ((c.reindex ε.symm).coord (.inr j)) := fun y hy => by
    rw [hS y hy, ← Set.forall_mem_range (p := fun a => y ∉ X.left.basicOpen a), ← hcoord,
      Set.forall_mem_image]
  have hV := isAffineOpen_preimage_of_le_coborderRange f hU hUW
  have hker := ker_preimageSections_eq_subspaceIdeal hU (c.reindex ε.symm) f hrange
  have hgenA := isGeneratedAlong_pushforwardModules f (structureModule Z) hU hV hUW _ hker
  obtain ⟨e⟩ := nonempty_deltaEquiv_of_isGeneratedAlong f hU hV
    (surjective_preimageSections f hU hUW) (c.reindex ε.symm) hker hgenA
  obtain ⟨g, hinj, hcoeff, -, -⟩ := hgenA
  have heq : deltaRelations hU c S = deltaRelations hU ((c.reindex ε.symm).reindex finSumFinEquiv)
      (Set.range (Fin.natAdd r)) := by
    rw [show (c.reindex ε.symm).reindex finSumFinEquiv = c.reindex σ from
      CoordinateSystem.ext fun _ => rfl, ← hσ, deltaRelations_reindex]
  exact ⟨g, hinj, hcoeff, hker.trans (congrArg Ideal.span hcoord.symm),
    ⟨(Submodule.quotEquivOfEq _ _ heq).trans e⟩⟩

set_option maxHeartbeats 400000 in
-- Modules over the ring of operators are slow to unify.
/-- **The socle of the delta module.** The generator is killed by the relations, the coordinates
act locally nilpotently, the vectors they kill are its multiples by functions, and the annihilator
of the generator among the functions is their ideal. -/
theorem exists_deltaSocle
    (φ : (differentialOperatorsOn X U ⧸ deltaRelations hU c S)
      ≃ₗ[differentialOperatorsOn X U] L) :
    ∃ ε : L, ε = φ (Submodule.Quotient.mk 1) ∧
      Submodule.span (differentialOperatorsOn X U) {ε} = ⊤ ∧
      (∀ i ∈ S, ∀ y : L, ∃ a : ℕ, mulOn X U (c.coord i) ^ a • y = 0) ∧
      (∀ a, mulOn X U a • ε = 0 ↔ a ∈ Ideal.span (c.coord '' S)) ∧
      (∀ y : L, (∀ i ∈ S, mulOn X U (c.coord i) • y = 0) → ∃ a, y = mulOn X U a • ε) ∧
      ∀ i, i ∉ S → ∀ a, (differentialFrameOn X hU c).op i • mulOn X U a • ε =
        mulOn X U (c.deriv i a) • ε := by
  let Y : Set X.left := (U : Set X.left) ∩ ⋂ i ∈ S, (X.left.basicOpen (c.coord i) : Set X.left)ᶜ
  have hYmem : ∀ y ∈ U, y ∈ Y ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i) := fun y hy => by
    simp [Y, hy]
  have hY : IsLocallyClosed Y := U.isOpen.isLocallyClosed.inter
    (isClosed_biInter fun i _ =>
      (X.left.basicOpen _).isOpen.isClosed_compl).isLocallyClosed
  obtain ⟨Z, f, _, _, hr⟩ := exists_smooth_immersion_of_charts hY fun x hx =>
    ⟨U, hU, n, c, S, hx.1, hYmem⟩
  have hrange : ∀ y ∈ U, y ∈ Set.range f.left ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i) :=
    fun y hy => hr ▸ hYmem y hy
  have hUW : U ≤ f.left.coborderRange := fun y hy h => h.2 ((hrange y hy).2 fun i hi hyi => by
    obtain ⟨z, hz, hzY⟩ := mem_closure_iff.1 h.1
      (X.left.basicOpen (c.coord i) : Set X.left) (X.left.basicOpen _).isOpen hyi
    exact (hrange z (X.left.basicOpen_le _ hz)).1 hzY i hi hz)
  obtain ⟨g, hinj, hcoeff, hker, ⟨ψ⟩⟩ := exists_deltaEquiv_pushforward hU c f hUW hrange
  let one : sectionsModule Z (structureModule Z) (f.left ⁻¹ᵁ U) :=
    (1 : Γ(Z.left, f.left ⁻¹ᵁ U))
  have hone : ∀ a, mulOn X U a • g one =
      g (preimageSections f U a : Γ(Z.left, f.left ⁻¹ᵁ U)) := fun a =>
    (hcoeff a one).trans (congrArg g ((congrArg (fun b : Γ(Z.left, f.left ⁻¹ᵁ U) => b * 1)
      (restrictSections_self Z _ _)).trans (mul_one (preimageSections f U a))))
  exact ⟨_, rfl, frameSocle_of_semiring k (differentialFrameOn X hU c) rfl (fun _ => rfl) rfl
    (operatorsRing_toSemiring X U) (differentialFrameOn_der_coord X hU c)
    (coe_differentialFrameOn_coeff X hU c) φ
    (fun i hi => Submodule.subset_span
      (Or.inl ⟨i, hi, coe_differentialFrameOn_coeff X hU c (c.coord i)⟩))
    (fun i hi => Submodule.subset_span (Or.inr ⟨i, hi, rfl⟩)) ψ (v := g one)
    (fun i hi => by
      have h : preimageSections f U (c.coord i) = 0 :=
        RingHom.mem_ker.1 (hker.ge (Ideal.subset_span ⟨i, hi, rfl⟩))
      exact ((hone (c.coord i)).trans (congrArg g h)).trans (map_zero g))
    fun a ha => hker.le (RingHom.mem_ker.2 (hinj (((hone a).symm.trans ha).trans
      (map_zero g).symm) : preimageSections f U a = 0))⟩

/-- **A function regular modulo the ideal of the coordinates is injective on the delta module.** -/
theorem injective_mulOn_smul_of_deltaEquiv
    (φ : (differentialOperatorsOn X U ⧸ deltaRelations hU c S)
      ≃ₗ[differentialOperatorsOn X U] L) {f : Γ(X.left, U)}
    (hf : IsSMulRegular (Γ(X.left, U) ⧸ Ideal.span (c.coord '' S)) f) :
    Function.Injective fun y : L => mulOn X U f • y := zeta% clean% by
  obtain ⟨ε, -, -, hnil, hann, hker, -⟩ := exists_deltaSocle hU c φ
  exact injective_smul_of_socle hnil hann hker hf

/-- **The intermediate extension of an irreducible subvariety is the delta module on each chart
off the boundary.** -/
theorem nonempty_deltaEquiv_of_subset_coborder [IsAlgClosed k] {Y : Set X.left}
    (hY : IsLocallyClosed Y) (hirr : IsIrreducible Y)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsIntermediateExtensionOfStructure X Y M) (hUY : (U : Set X.left) ⊆ coborder Y)
    (hS : ∀ y ∈ U, y ∈ Y ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i)) :
    Nonempty ((differentialOperatorsOn X U ⧸ deltaRelations hU c S)
      ≃ₗ[differentialOperatorsOn X U] dSections M U) := by
  obtain ⟨Z, f, _, _, _, rfl⟩ := exists_irreducible_smooth_immersion hY hirr hM
  obtain ⟨φ⟩ := nonempty_iso_over_pushforward f hM
  have hW : U ≤ f.left.coborderRange := hUY
  obtain ⟨-, -, -, -, ⟨e⟩⟩ := exists_deltaEquiv_pushforward hU c f hW hS
  exact nonempty_linearEquiv_of_inverse e (SheafOfModules.overApp_add φ.inv hW)
    (SheafOfModules.overApp_smul φ.inv hW) (v := SheafOfModules.overApp φ.hom hW)
    (fun x => congr(($(φ.inv_hom_id)).val.app (Opposite.op (Over.mk (homOfLE hW))) x))
    fun x => congr(($(φ.hom_inv_id)).val.app (Opposite.op (Over.mk (homOfLE hW))) x)

end SatakePackage.LanglandsSatake

/-
The quotient of a global datum by the image of an integrable highest weight module.
-/
import Canon.Lemmas.Tilting.Ribbon.GlobalDatumWeight
import Canon.Lemmas.Tilting.Ribbon.GlobalDatumBar
import Canon.Lemmas.Tilting.Ribbon.GlobalDatumMember
import Canon.Lemmas.Tilting.Ribbon.GlobalDatumReached
import Canon.Lemmas.Crystal.UqString
import Canon.Lemmas.Crystal.Sl2Tensor

/-!
# The quotient datum

Let `D` be a global datum on a module `M` of the generic quantum group (`Tilting.GlobalDatum`).

* `Tilting.GlobalDatum.exists_quotient_of_span`: if a submodule `N` of `M` over the quantum
  group is the span, over `ℚ(q)`, of the members of the basis with index in a set `S`, and the
  bar map `Ψ` preserves `N`, then the classes of the members with index outside `S`, with the map
  induced by `Ψ`, make up a global datum of `M ⧸ N`.
* `Tilting.GlobalDatum.exists_quotient`: the quotient step of the filtration lemma: this holds
  for the image `N = φ (V(n))` of an injective homomorphism `φ : V(n) → M` that sends the
  highest weight vector to a member of the basis, and `S` the set of the members reached by `φ`.

The quotient map is linear over the quantum group, so it preserves weights and commutes with
Kashiwara's operators `f̃_i` (`QuantumGroup.Uq.kashiwaraF_map`); it sends the span of the members
over a subalgebra of `ℚ(q)` into the span of the classes of the members outside `S`
(`Tilting.GlobalDatum.mkQ_mem_span_compl`), and these classes are a basis of the quotient
(`linearIndependent_mkQ_compl`, `span_range_mkQ_compl`).
-/

open scoped Pointwise

namespace Tilting

open QuantumGroup

variable {I : Type*} {C : CartanDatum I} {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]

namespace GlobalDatum

section Quotient

variable (D : GlobalDatum C M)
  (N : Submodule (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M)
  (S : Set D.ι)

/-- The quotient map sends the span of the members of a global datum, over a subalgebra of
`ℚ(q)`, into the span of the classes of the members outside `S`, when the members in `S` lie in
the submodule. -/
theorem mkQ_mem_span_compl (hS : ∀ b ∈ S, D.G b ∈ N) {R₀ : Type*} [CommSemiring R₀]
    {_ : Algebra R₀ (RatFunc ℚ)} (A : Subalgebra R₀ (RatFunc ℚ)) {x : M}
    (hx : x ∈ Submodule.span A (Set.range D.G)) :
    N.mkQ x ∈ Submodule.span A (Set.range fun b : ↥Sᶜ => N.mkQ (D.G b)) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    by_cases hb : b ∈ S
    · have h0 : N.mkQ (D.G b) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr (hS b hb)
      rw [h0]
      exact zero_mem _
    · exact Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have h : N.mkQ (a • x) = a • N.mkQ x := by
      change N.mkQ ((a : RatFunc ℚ) • x) = (a : RatFunc ℚ) • N.mkQ x
      exact Submodule.Quotient.mk_smul N (a : RatFunc ℚ) x
    rw [h]
    exact Submodule.smul_mem _ a hx

/-- The classes of the members outside `S` are linearly independent in the quotient by a
submodule that is the span of the members in `S`. -/
theorem linearIndependent_mkQ_compl
    (hN : (N : Set M) = Submodule.span (RatFunc ℚ) (D.G '' S)) :
    LinearIndependent (RatFunc ℚ) fun b : ↥Sᶜ => N.mkQ (D.G b) := by
  have hli : LinearIndependent (RatFunc ℚ) fun b : ↥Sᶜ => D.G b :=
    D.linearIndependent.comp _ Subtype.val_injective
  have hdis := D.linearIndependent.disjoint_span_image (disjoint_compl_left (a := S))
  have hker : LinearMap.ker (N.mkQ.restrictScalars (RatFunc ℚ)) =
      Submodule.span (RatFunc ℚ) (D.G '' S) := by
    refine SetLike.coe_injective ?_
    rw [← hN]
    ext x
    exact Submodule.Quotient.mk_eq_zero N
  have hrange : Set.range (fun b : ↥Sᶜ => D.G b) = D.G '' Sᶜ := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, b.2, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
  exact hli.map (f := N.mkQ.restrictScalars (RatFunc ℚ)) (by rw [hrange, hker]; exact hdis)

/-- The classes of the members outside `S` span the quotient by a submodule that contains the
members in `S`. -/
theorem span_range_mkQ_compl (hS : ∀ b ∈ S, D.G b ∈ N) :
    Submodule.span (RatFunc ℚ) (Set.range fun b : ↥Sᶜ => N.mkQ (D.G b)) = ⊤ := by
  classical
  have key : ∀ x ∈ Submodule.span (RatFunc ℚ) (Set.range D.G),
      N.mkQ x ∈ Submodule.span (RatFunc ℚ) (Set.range fun b : ↥Sᶜ => N.mkQ (D.G b)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      by_cases hb : b ∈ S
      · have h0 : N.mkQ (D.G b) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr (hS b hb)
        rw [h0]
        exact zero_mem _
      · exact Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      have h : N.mkQ (a • x) = a • N.mkQ x := Submodule.Quotient.mk_smul N a x
      rw [h]
      exact Submodule.smul_mem _ a hx
  refine eq_top_iff.mpr fun t _ => ?_
  obtain ⟨x, rfl⟩ := N.mkQ_surjective t
  exact key x (by rw [D.span_eq_top]; trivial)

/-- **The quotient datum.**  Let `N` be a submodule, over the quantum group, of a module with
a global datum, which is the span of the members with index in a set `S` and is preserved by the
bar map `Ψ`.  Then the classes of the members with index outside `S`, with the map induced by
`Ψ`, make up a global datum of the quotient by `N`. -/
theorem exists_quotient_of_span
    (hN : (N : Set M) = Submodule.span (RatFunc ℚ) (D.G '' S))
    (hΨ : ∀ x ∈ N, D.Ψ x ∈ N) :
    ∃ (D' : GlobalDatum C (M ⧸ N)) (e : D'.ι ≃ ↥Sᶜ),
      ∀ b, D'.G b = Submodule.Quotient.mk (D.G (e b)) := by
  classical
  have hS : ∀ b ∈ S, D.G b ∈ N := fun b hb => by
    have h : D.G b ∈ (N : Set M) := by
      rw [hN]
      exact Submodule.subset_span ⟨b, hb, rfl⟩
    exact h
  have : Fintype D.ι := D.fintype
  have hwt' : ∀ b : ↥Sᶜ, N.mkQ (D.G b) ∈ weightSpace (genericParameter ℚ)
      (RootDatum.rootLattice C) (M ⧸ N) (D.wt b) :=
    fun b => Uq.map_mem_weightSpace N.mkQ (D.mem_weightSpace b)
  have htop' := span_range_mkQ_compl D N S hS
  have hQ1 : IsTypeOne (genericParameter ℚ) (RootDatum.rootLattice C) (M ⧸ N) :=
    isTypeOne_of_span_eq_top (fun b : ↥Sᶜ => N.mkQ (D.G b)) (fun b => D.wt b) htop' hwt'
      (fun b i => D.dvd_wt b i)
  have hQn := fun (i : I) (x : M ⧸ N) =>
    exists_pow_smul_eq_zero_of_span_eq_top (fun b : ↥Sᶜ => N.mkQ (D.G b)) (fun b => D.wt b)
      htop' hwt' i x
  have hπF : ∀ i x, Uq.kashiwaraF (genericParameter ℚ) (RootDatum.rootLattice C) (M ⧸ N) i
      (N.mkQ x) = N.mkQ (Uq.kashiwaraF (genericParameter ℚ) (RootDatum.rootLattice C) M i x) :=
    fun i x => Uq.kashiwaraF_map i (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i) D.isTypeOne
      (fun v => (D.exists_pow_smul_eq_zero i v).1) (fun v => (D.exists_pow_smul_eq_zero i v).2)
      hQ1 (fun v => (hQn i v).1) (fun v => (hQn i v).2) N.mkQ x
  have hX : ∀ x ∈ (RatFunc.X : RatFunc ℚ) • Submodule.span Crystal.regularAtZero
      (Set.range D.G), N.mkQ x ∈ (RatFunc.X : RatFunc ℚ) • Submodule.span Crystal.regularAtZero
        (Set.range fun b : ↥Sᶜ => N.mkQ (D.G b)) := fun x hx =>
    Crystal.map_mem_X_smul (N.mkQ.restrictScalars (RatFunc ℚ))
      (fun y hy => mkQ_mem_span_compl D N S hS Crystal.regularAtZero hy) hx
  let Ψ' : M ⧸ N →+ M ⧸ N :=
    QuotientAddGroup.map N.toAddSubgroup N.toAddSubgroup D.Ψ (fun x hx => hΨ x hx)
  have hΨ' : ∀ x, Ψ' (N.mkQ x) = N.mkQ (D.Ψ x) := fun x => rfl
  refine ⟨{
    ι := ↥Sᶜ
    fintype := Fintype.ofFinite _
    G := fun b => N.mkQ (D.G b)
    wt := fun b => D.wt b
    linearIndependent := linearIndependent_mkQ_compl D N S hN
    span_eq_top := htop'
    mem_weightSpace := hwt'
    dvd_wt := fun b i => D.dvd_wt b i
    smul_mem := fun u hu b => by
      have h := mkQ_mem_span_compl D N S hS (laurentSubalgebra ℚ ℚ) (D.smul_mem u hu b)
      rwa [map_smul] at h
    kashiwaraF_G := fun i b => by
      rcases D.kashiwaraF_G i b with ⟨b', h⟩ | h
      · have h1 := hX _ h
        rw [map_sub, ← hπF] at h1
        by_cases hb' : b' ∈ S
        · right
          have h0 : N.mkQ (D.G b') = 0 := (Submodule.Quotient.mk_eq_zero N).mpr (hS b' hb')
          rwa [h0, sub_zero] at h1
        · exact Or.inl ⟨⟨b', hb'⟩, h1⟩
      · right
        have h1 := hX _ h
        rwa [← hπF] at h1
    Ψ := Ψ'
    Ψ_smul := fun a t => by
      obtain ⟨x, rfl⟩ := N.mkQ_surjective t
      have h1 : a • N.mkQ x = N.mkQ (a • x) := (Submodule.Quotient.mk_smul N a x).symm
      have h2 : ratFuncBar a • N.mkQ (D.Ψ x) = N.mkQ (ratFuncBar a • D.Ψ x) :=
        (Submodule.Quotient.mk_smul N _ _).symm
      rw [h1, hΨ', hΨ', D.Ψ_smul, h2]
    Ψ_E := fun i t => by
      obtain ⟨x, rfl⟩ := N.mkQ_surjective t
      rw [← map_smul, hΨ', hΨ', D.Ψ_E, map_smul]
    Ψ_F := fun i t => by
      obtain ⟨x, rfl⟩ := N.mkQ_surjective t
      rw [← map_smul, hΨ', hΨ', D.Ψ_F, map_smul]
    Ψ_K := fun μ t => by
      obtain ⟨x, rfl⟩ := N.mkQ_surjective t
      rw [← map_smul, hΨ', hΨ', D.Ψ_K, map_smul]
    Ψ_G := fun b => by rw [hΨ', D.Ψ_G] }, Equiv.refl _, fun b => rfl⟩

end Quotient

/-- The quotient step of the filtration lemma: for an injective homomorphism `φ : V(n) → M`
that sends the highest weight vector to a member of the basis of a global datum, the module
`M / φ (V(n))` has a global datum whose basis consists of the classes of the members that are
not reached by `φ`, with the map induced by `Ψ`. -/
theorem exists_quotient (D : GlobalDatum C M) {n : I → ℕ}
    (φ : IntegrableModule.RootForm C n →ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)] M)
    (hφ : Function.Injective φ) {b₀ : D.ι}
    (hb₀ : φ (IntegrableModule.RootForm.vector C n) = D.G b₀)
    {β : Type} {g : β → IntegrableModule.RootForm C n} (hg : IsGlobalFamily C n g) :
    ∃ (D' : GlobalDatum C (M ⧸ LinearMap.range φ)) (e : D'.ι ≃ ↥(D.reached φ)ᶜ),
      ∀ b, D'.G b = Submodule.Quotient.mk (D.G (e b)) := by
  refine exists_quotient_of_span D (LinearMap.range φ) (D.reached φ)
    (D.range_eq_span_reached_of_forall_exists φ hg
      (fun b => D.exists_eq_of_isGlobalFamily φ hφ hb₀ hg b)).1 ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨IntegrableModule.RootForm.bar C n x, (D.Ψ_map φ (by rw [hb₀, D.Ψ_G]) x).symm⟩

end GlobalDatum

end Tilting

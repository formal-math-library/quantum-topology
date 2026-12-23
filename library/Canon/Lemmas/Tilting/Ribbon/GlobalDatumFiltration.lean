/-
The filtration lemma for global data.
-/
import Canon.Lemmas.Tilting.Ribbon.GlobalDatumWeight
import Canon.Lemmas.Tilting.Ribbon.GlobalDatumHighest
import Canon.Lemmas.Tilting.Ribbon.RootFormEmbed
import Canon.Lemmas.Tilting.Ribbon.GlobalDatumMember
import Canon.Lemmas.Tilting.Ribbon.GlobalDatumReached
import Canon.Lemmas.Tilting.Ribbon.GlobalDatumQuotient
import Canon.Lemmas.Tilting.Ribbon.GlobalFamily

/-!
# The filtration lemma for global data

Let `D` be a global datum on a module `M` of the generic quantum group of a Cartan datum of
finite type: a finite basis `G` of weight vectors whose span `M_A'` over `A' = ℚ[q, q⁻¹]` is
stable under Lusztig's form `U_A'`, which Kashiwara's operators permute modulo `q` times its
span over the functions regular at `0`, fixed by a bar map `Ψ`.

* `Tilting.GlobalDatum.hasFiltration`: the lattice `M_A'` has a filtration by submodules over
  `U_A'` whose successive quotients are lattices `V_A'(n) = U_A' v_n` of integrable highest
  weight modules.

The proof is an induction on the number of members.  A member of maximal weight is a highest
weight vector, the image of `v_n` under an embedding `φ` of some `V(n)`; `φ` maps a global
family of `V(n)` to members of `G`, so `φ (U_A' v_n)` is the span over `A'` of the members in
the image of `φ`, a submodule of `M_A'` isomorphic to `V_A'(n)`; the other members give a global
datum of `M / φ (V(n))`, whose lattice is the quotient of `M_A'` by `φ (U_A' v_n)`.
-/

namespace Tilting

open QuantumGroup

universe u

variable {I : Type*} {C : CartanDatum I} {M : Type u} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]

/-- A vector that is a combination over a subring of a linearly independent family and lies in
the span over the field of a part of the family is a combination over the subring of that
part. -/
theorem mem_span_image_of_mem_span_range {ι : Type*} {G : ι → M}
    (hG : LinearIndependent (RatFunc ℚ) G) {S : Set ι} {x : M}
    (h1 : x ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range G))
    (h2 : x ∈ Submodule.span (RatFunc ℚ) (G '' S)) :
    x ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (G '' S) := by
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  rw [Finsupp.mem_span_image_iff_linearCombination] at h2
  obtain ⟨l, hl, hl2⟩ := h2
  have h3 : (c.mapRange (fun a : laurentSubalgebra ℚ ℚ => (a : RatFunc ℚ)) rfl) = l := by
    apply hG
    rw [hl2, Finsupp.linearCombination_apply]
    exact Finsupp.sum_mapRange_index (fun _ => zero_smul _ _)
  have h4 : ∀ b ∈ c.support, b ∈ S := by
    intro b hb
    have h5 : l b ≠ 0 := by
      rw [← h3, Finsupp.mapRange_apply]
      intro h6
      exact (Finsupp.mem_support_iff.mp hb) (Subtype.ext h6)
    exact hl (Finsupp.mem_support_iff.mpr h5)
  refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨b, h4 b hb, rfl⟩

/-- The induction of the filtration lemma: global data with `k` members. -/
theorem GlobalDatum.hasFiltration_of_card [Fintype I] (hC : C.IsFiniteType) (k : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module (RatFunc ℚ) M]
      [Module (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]
      [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        M] (D : GlobalDatum C M), Nat.card D.ι = k →
      HasFiltration (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) (RationalWeyl C)
        D.lattice := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M _ _ _ _ D hk
    have := D.fintype
    rcases isEmpty_or_nonempty D.ι with hι | hι
    · have h0 : ∀ z ∈ D.lattice, z = 0 := by
        intro z hz
        rw [D.mem_lattice, Set.range_eq_empty, Submodule.span_empty] at hz
        exact hz
      have : Subsingleton D.lattice :=
        ⟨fun x y => Subtype.ext (by rw [h0 x x.2, h0 y y.2])⟩
      exact hasFiltration_of_subsingleton (RationalWeyl C)
    · obtain ⟨b₀, n, hv⟩ := D.exists_isHighestWeightVector hC
      have := D.finiteDimensional
      obtain ⟨φ, hφv, hφ⟩ := exists_linearMap_rootForm hC hv
      obtain ⟨β, _, g, hg⟩ := exists_isGlobalFamily hC n
      obtain ⟨hr1, hr2⟩ := D.range_eq_span_reached_of_forall_exists φ hg
        (D.exists_eq_of_isGlobalFamily φ hφ hφv hg)
      obtain ⟨D', e, hD'⟩ := D.exists_quotient φ hφ hφv hg
      have hb₀ : b₀ ∈ D.reached φ := ⟨_, hφv⟩
      have hcard : Nat.card D'.ι < k := by
        rw [← hk, Nat.card_congr e]
        exact Finite.card_subtype_lt (x := b₀) (fun h => h hb₀)
      have ih' := ih _ hcard (M ⧸ LinearMap.range φ) D' rfl
      -- the quotient map carries the lattice onto the lattice of the quotient datum
      have hmk : ∀ x ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range D.G),
          (Submodule.Quotient.mk x : M ⧸ LinearMap.range φ) ∈
            Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range D'.G) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨b, rfl⟩ := hx
          by_cases hb : b ∈ D.reached φ
          · rw [(Submodule.Quotient.mk_eq_zero _).mpr hb]
            exact Submodule.zero_mem _
          · refine Submodule.subset_span ⟨e.symm ⟨b, hb⟩, ?_⟩
            rw [hD', Equiv.apply_symm_apply]
        | zero => exact Submodule.zero_mem _
        | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
        | smul a x _ hx => exact Submodule.smul_mem _ a hx
      have hsurj : ∀ y ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range D'.G),
          ∃ x ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range D.G),
            (Submodule.Quotient.mk x : M ⧸ LinearMap.range φ) = y := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨b, rfl⟩ := hy
          exact ⟨D.G (e b), Submodule.subset_span ⟨_, rfl⟩, (hD' b).symm⟩
        | zero => exact ⟨0, Submodule.zero_mem _, rfl⟩
        | add y z _ _ hy hz =>
          obtain ⟨x, hx, rfl⟩ := hy
          obtain ⟨x', hx', rfl⟩ := hz
          exact ⟨x + x', Submodule.add_mem _ hx hx', rfl⟩
        | smul a y _ hy =>
          obtain ⟨x, hx, rfl⟩ := hy
          exact ⟨a • x, Submodule.smul_mem _ a hx, rfl⟩
      let f : D.lattice →ₗ[Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)] D'.lattice :=
        { toFun := fun x => ⟨Submodule.Quotient.mk x.1, hmk x.1 x.2⟩
          map_add' := fun x y => rfl
          map_smul' := fun u x => rfl }
      have hf : Function.Surjective f := by
        rintro ⟨y, hy⟩
        obtain ⟨x, hx, rfl⟩ := hsurj y hy
        exact ⟨⟨x, hx⟩, rfl⟩
      have hker : ∀ x : D.lattice, x ∈ LinearMap.ker f ↔ x.1 ∈ LinearMap.range φ := by
        intro x
        rw [LinearMap.mem_ker]
        constructor
        · intro h
          exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val h)
        · intro h
          exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr h)
      have hN : HasFiltration (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) (RationalWeyl C)
          (LinearMap.ker f) := by
        have hmem : ∀ w ∈ Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
            {IntegrableModule.RootForm.vector C n},
            φ w ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range D.G) := by
          intro w hw
          have h1 : φ w ∈ (Submodule.span (laurentSubalgebra ℚ ℚ) (D.G '' D.reached φ) : Set M) := by
            rw [← hr2]
            exact ⟨w, hw, rfl⟩
          exact Submodule.span_mono (Set.image_subset_range _ _) h1
        let ψ : ↥(Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
            {IntegrableModule.RootForm.vector C n}) →ₗ[Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)]
            LinearMap.ker f :=
          { toFun := fun w => ⟨⟨φ w.1, hmem w.1 w.2⟩, (hker _).mpr ⟨w.1, rfl⟩⟩
            map_add' := fun w w' => Subtype.ext (Subtype.ext (map_add φ w.1 w'.1))
            map_smul' := fun u w => Subtype.ext (Subtype.ext (map_smul φ (u : Uq (RatFunc ℚ)
              (genericParameter ℚ) (RootDatum.rootLattice C)) w.1)) }
        have hψ : Function.Bijective ψ := by
          constructor
          · intro w w' h
            exact Subtype.ext (hφ (congrArg (fun z => z.1.1) h))
          · rintro ⟨⟨x, hx⟩, hx'⟩
            have h1 : x ∈ LinearMap.range φ := (hker ⟨x, hx⟩).mp hx'
            have h2 : x ∈ (Submodule.span (RatFunc ℚ) (D.G '' D.reached φ) : Set M) := by
              rw [← hr1]; exact h1
            have h3 := mem_span_image_of_mem_span_range D.linearIndependent hx h2
            have h4 : x ∈ φ '' (Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
                {IntegrableModule.RootForm.vector C n} :
                  Set (IntegrableModule.RootForm C n)) := by
              rw [hr2]; exact h3
            obtain ⟨w, hw, rfl⟩ := h4
            exact ⟨⟨w, hw⟩, rfl⟩
        exact hasFiltration_of_linearEquiv_apply (W := RationalWeyl C) (i := n)
          (LinearEquiv.ofBijective ψ hψ).symm
      exact HasFiltration.of_submodule_quotient (LinearMap.ker f) hN
        (ih'.of_linearEquiv (f.quotKerEquivOfSurjective hf).symm)

/-- **The filtration lemma.**  For a Cartan datum of finite type, the lattice of a global datum
on a module of the generic quantum group has a filtration by submodules over Lusztig's form
`U_A'`, `A' = ℚ[q, q⁻¹]`, whose successive quotients are lattices `V_A'(n) = U_A' v_n` of
integrable highest weight modules. -/
theorem GlobalDatum.hasFiltration [Fintype I] (hC : C.IsFiniteType)
    [FiniteDimensional (RatFunc ℚ) M] (D : GlobalDatum C M) :
    HasFiltration (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) (RationalWeyl C) D.lattice :=
  GlobalDatum.hasFiltration_of_card hC _ M D rfl

end Tilting

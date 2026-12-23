/-
The group of a closed fibration less some regular fibres.
-/
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.BorderedPresentation
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.TubesFilling
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Fibre
import Canon.Lemmas.Manifold3.SeifertIsotopy.TorusGroup
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceSetup

/-!
# The complement of regular fibres

A closed oriented Seifert fibred manifold less finitely many, and at least one, regular fibres has
a bordered Seifert group, in which small tori round the fibres left out give the boundary
subgroups up to conjugation and the fibres on them the fibre up to direction.

## Main results

* `LowDimensionalTopology.Chambers.exists_bordered_complement`.

This file contains auxiliary lemmas only.
-/

open Set Topology FundamentalGroup Manifold3 NormalSurfaces.SeifertClass
open Canon.AxisPunctures (base)
open LowDimensionalTopology.SeifertBordered
open scoped Manifold

noncomputable section

namespace LowDimensionalTopology.Chambers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A pair of powers with exponents of absolute value one generates what the pair does. -/
theorem closure_pair_zpow_units {G : Type*} [Group G] (a b : G) (s s' : ℤˣ) :
    Subgroup.closure {a ^ (s : ℤ), b ^ (s' : ℤ)} = Subgroup.closure {a, b} := by
  have key : ∀ (u v : ℤˣ) (p q : G),
      Subgroup.closure {p ^ (u : ℤ), q ^ (v : ℤ)} ≤ Subgroup.closure {p, q} := fun u v p q => by
    have hp : p ∈ Subgroup.closure ({p, q} : Set G) :=
      Subgroup.subset_closure (k := ({p, q} : Set G)) (Set.mem_insert p {q})
    have hq : q ∈ Subgroup.closure ({p, q} : Set G) :=
      Subgroup.subset_closure (k := ({p, q} : Set G))
        (Set.mem_insert_of_mem p (Set.mem_singleton q))
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with hx | hx <;> rw [hx]
    · exact Subgroup.zpow_mem (Subgroup.closure ({p, q} : Set G)) hp (u : ℤ)
    · exact Subgroup.zpow_mem (Subgroup.closure ({p, q} : Set G)) hq (v : ℤ)
  have hinv : ∀ (u : ℤˣ) (z : G), (z ^ (u : ℤ)) ^ (u : ℤ) = z := fun u z => by
    rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  refine le_antisymm (key s s' a b) (le_trans (le_of_eq ?_) (key s s' (a ^ (s : ℤ)) (b ^ (s' : ℤ))))
  rw [hinv, hinv]

/-- An element is trivial if a conjugate of it or of its inverse is. -/
theorem eq_one_of_conj_zpow_units {G : Type*} [Group G] {C z : G} {s : ℤˣ}
    (h : C * z ^ (s : ℤ) * C⁻¹ = 1) : z = 1 := by
  rw [conj_eq_one_iff] at h
  rcases Int.units_eq_one_or s with hs | hs <;> simpa [hs] using h

/-- **The complement of regular fibres has a bordered Seifert group.** -/
theorem exists_bordered_complement (o : Manifold.Orientation (𝓡 3) M) (S : SeifertFibration M)
    {m : ℕ} (V : Fin (m + 1) → S.FibredTube) (hV1 : ∀ j, (V j).α = 1)
    (hVc : Function.Injective fun j => S.fibreMk (V j).centre) {A : Set M}
    (hA : A = (⋃ j, (V j).core)ᶜ) :
    PathConnectedSpace A ∧ ∃ (ε : Bool) (g r : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ) (a₀ : A)
      (e : FundamentalGroup A a₀ ≃* BorderedGroup ε g (m + 1) α β),
      (ε = false → g ≠ 0) ∧ (∀ i, 2 ≤ α i) ∧ (∀ i, IsCoprime (α i : ℤ) (β i)) ∧
      ∀ j, ∃ (T : S.FibredTube)
        (hT : ∀ p : Metric.closedBall (0 : ℂ) 1 × Circle, (p.1 : ℂ) ≠ 0 → T.toFun p ∈ A),
        T.core = (V j).core ∧
        ∃ (t : Path (boundaryMap T (boundaryPoint_mem T hT) (1, 1)) a₀)
          (C : BorderedGroup ε g (m + 1) α β),
          ((FundamentalGroup.map (boundaryMap T (boundaryPoint_mem T hT)) (1, 1)).range.map
              (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath t).toMonoidHom)) =
            (peripheralSubgroup j).map (MulAut.conj C).toMonoidHom ∧
          (e (fundamentalGroupMulEquivOfPath t (FundamentalGroup.map
              (boundaryMap T (boundaryPoint_mem T hT)) (1, 1) (torusClass (1, 1) T.p T.α))) =
              C * fibre * C⁻¹ ∨
            e (fundamentalGroupMulEquivOfPath t (FundamentalGroup.map
              (boundaryMap T (boundaryPoint_mem T hT)) (1, 1) (torusClass (1, 1) T.p T.α))) =
              C * fibre⁻¹ * C⁻¹) := by
  classical
  obtain ⟨I, ⟨-, h⟩, -⟩ := S.existsUnique_normalised o
  obtain ⟨r, W, β, J, F, s, hpos, hJ, hJW, hF, hreg, hs, hidx, hpc, hout, hfill, hα⟩ :=
    exists_setup_of_fillers h V hV1 hVc
  obtain ⟨D, hsub, gen, hgen, hgen₀, hgen₁, hgen₂⟩ := exists_twistedFree_of_chart
    (hasSignedBases_of_hasInvariants h) hpos hJ hJW hF hreg hs hidx hpc hout
  subst hF
  have hdisj : Pairwise fun k l => Disjoint (range (D.tube k).toFun) (range (D.tube l).toFun) :=
    fun k l h => D.disjoint_tube hJ.injective h
  set U := S.fibreMk ⁻¹' (range fun k : Fin (r + m + 1) => J ((k : ℕ) : ℂ))ᶜ with hUdef
  have hU : U = (⋃ k, (D.tube k).core)ᶜ := by
    rw [hUdef, preimage_compl]
    congr 1
    ext y
    simp only [mem_preimage, mem_range, mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, (D.tube k).mem_core_iff.2 (hk.symm.trans (D.tube_centre k).symm)⟩,
      fun ⟨k, hk⟩ => ⟨k, ((D.tube_centre k).symm.trans ((D.tube k).mem_core_iff.1 hk).symm)⟩⟩
  have hcore : ∀ j : Fin (m + 1), (D.tube (Fin.natAdd r j)).core = (V j).core := fun j =>
    Set.ext fun y => by
      rw [(D.tube _).mem_core_iff, (V j).mem_core_iff, D.tube_centre, hJW, hfill]
  let K : Set (Fin (r + m + 1)) := range (Fin.castAdd (m + 1))
  have hA' : A = (⋃ (l) (_ : l ∉ K), (D.tube l).core)ᶜ := by
    rw [hA]
    congr 1
    refine Subset.antisymm (iUnion_subset fun j => ?_) (iUnion₂_subset fun l hl => ?_)
    · rw [← hcore j]
      exact subset_iUnion₂_of_subset (Fin.natAdd r j) (by
        rintro ⟨i, hi⟩
        have := congrArg Fin.val hi
        simp at this
        omega) subset_rfl
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (m + 1), Fin.natAdd r j = l :=
        Fin.addCases (m := r) (n := m + 1) (motive := fun l => l ∉ K → ∃ j, Fin.natAdd r j = l)
          (fun i hi => absurd ⟨i, rfl⟩ hi) (fun j _ => ⟨j, rfl⟩) l hl
      rw [hcore]
      exact subset_iUnion (fun j => (V j).core) j
  have hUA : U ⊆ A := hA' ▸ hU ▸ compl_subset_compl.2
    (iUnion₂_subset fun l _ => subset_iUnion (fun l => (D.tube l).core) l)
  let ι₀ : C(discSpace S J (r + m + 1), U) := ContinuousMap.inclusion hsub
  have hAU : ∀ k z, (D.tube k).boundaryPoint z ∈ U := fun k z =>
    hsub (boundaryPoint_mem (D.tube k) (D.tube_mem k) z)
  let t : ∀ k, Path (boundaryMap (D.tube k) (hAU k) (1, 1))
      (ι₀ (D.sectionMap (base (r + m + 1)))) := fun k => (D.tether k).map ι₀.continuous
  obtain ⟨hsurj, hmer, hext⟩ :=
    surjective_and_exists_monoidHom_of_tubes_mem hdisj hU hAU t K hA' hUA
  let ι : C(U, A) := ContinuousMap.inclusion hUA
  set π := FundamentalGroup.map ι (ι₀ (D.sectionMap (base (r + m + 1))))
  set pushed := FundamentalGroup.map ι₀ (D.sectionMap (base (r + m + 1)))
  have htr : ∀ k (a b : ℤ), fundamentalGroupMulEquivOfPath (t k)
      (FundamentalGroup.map (boundaryMap (D.tube k) (hAU k)) _ (torusClass (1, 1) a b)) =
      pushed (fundamentalGroupMulEquivOfPath (D.tether k)
        (FundamentalGroup.map (boundaryMap (D.tube k) (boundaryPoint_mem _ (D.tube_mem k))) _
          (torusClass (1, 1) a b))) := fun k a b => by
    rw [map_fundamentalGroupMulEquivOfPath]
    exact congrArg (fundamentalGroupMulEquivOfPath (t k)) (map_comp_apply ι₀
      (boundaryMap (D.tube k) (boundaryPoint_mem (D.tube k) (D.tube_mem k))) (1, 1)
      (torusClass (1, 1) a b))
  let α' : Fin r → ℕ := fun i => (W (Fin.castAdd (m + 1) i)).α
  let β' : Fin r → ℤ := fun i => β (Fin.castAdd (m + 1) i)
  have hword : ∀ i, pushed (coneLoop D.sectionMap (Fin.castAdd (m + 1) i)) ^ α' i *
      gen none ^ β' i = pushed (coneLoop D.sectionMap (Fin.castAdd (m + 1) i) ^ α' i *
        D.fibreClass ^ β' i) := fun i => by
    rw [hgen₀, map_mul, map_pow, map_zpow]
  obtain ⟨e, he₀, hej⟩ := exists_mulEquiv_of_isTwistedFree (α := α') (β := β') hgen
    (c := fun k => pushed (coneLoop D.sectionMap k)) hgen₁ hgen₂
    (fun k => hgen₀ ▸ (D.fibreClass_commute _).map pushed) π hsurj
    (fun i => by
      have h1 := hmer (Fin.castAdd (m + 1) i) ⟨i, rfl⟩
      rw [htr, D.map_meridian] at h1
      rw [hword]
      refine eq_one_of_conj_zpow_units (C := π (pushed (D.conj (Fin.castAdd (m + 1) i))))
        (s := D.sign (Fin.castAdd (m + 1) i)) (Eq.trans ?_ h1)
      simp only [map_mul, map_inv, map_zpow, map_pow, α', β'])
    (fun θ hθ => hext θ fun k hk => by
      obtain ⟨i, rfl⟩ := hk
      rw [htr, D.map_meridian]
      simp only [map_mul, map_inv, map_zpow]
      have h1 := hθ i
      rw [hword, map_mul pushed, map_mul θ] at h1
      simp only [map_pow, map_zpow, α', β'] at h1 ⊢
      rw [h1, one_zpow, mul_one, mul_inv_cancel])
  refine ⟨?_, I.orientableBase, I.genus, r, α', β', _, e, genus_ne_zero_of_hasInvariants h, hα,
    fun i => ?_, fun j => ?_⟩
  · have := S.t2Space_fibreSpace
    obtain ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace
      (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3))
    have : ConnectedSpace (Quotient S.fibres) :=
      S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
    have hAR : A = S.fibreMk ⁻¹' (range fun j => S.fibreMk (V j).centre)ᶜ := by
      rw [hA, preimage_compl]
      congr 1
      ext y
      simp only [mem_iUnion, mem_preimage, mem_range, (V _).mem_core_iff, eq_comm]
    rw [hAR]
    refine pathConnectedSpace_preimage (finite_range _).isClosed.isOpen_compl ?_
    simpa using Surface.isConnected_compl_discs_union (M := Quotient S.fibres) (n := 0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      (finite_range fun j => S.fibreMk (V j).centre)
      (fun x _ => isPlanarAt_of_charted x) fun j => j.elim0
  · obtain ⟨a, ha, -⟩ := D.map_sectionCurve (Fin.castAdd (m + 1) i)
    exact ⟨a, -(D.tube (Fin.castAdd (m + 1) i)).p, by linear_combination ha⟩
  set k := Fin.natAdd r j with hk
  set T := D.tube k
  have hT : ∀ p : Metric.closedBall (0 : ℂ) 1 × Circle, (p.1 : ℂ) ≠ 0 → T.toFun p ∈ A := fun p hp =>
    hUA (hsub (D.tube_mem k p hp))
  refine ⟨T, hT, hcore j, (t k).map ι.continuous, e (π (pushed (D.conj k))), ?_⟩
  have hΘ : ∀ a b, e (fundamentalGroupMulEquivOfPath ((t k).map ι.continuous)
      (FundamentalGroup.map (boundaryMap T (boundaryPoint_mem T hT)) (1, 1)
        (torusClass (1, 1) a b))) =
      e (π (pushed (fundamentalGroupMulEquivOfPath (D.tether k) (FundamentalGroup.map
        (boundaryMap T (boundaryPoint_mem _ (D.tube_mem k))) _
          (torusClass (1, 1) a b))))) := fun a b => by
    rw [← htr, map_fundamentalGroupMulEquivOfPath]
    exact congrArg (fun z => e (fundamentalGroupMulEquivOfPath ((t k).map ι.continuous) z))
      (map_comp_apply ι (boundaryMap T (hAU k)) (1, 1) (torusClass (1, 1) a b))
  set C := e (π (pushed (D.conj k)))
  set d : ℤ := (D.sign k : ℤ)
  have hfib : e (π (pushed (fundamentalGroupMulEquivOfPath (D.tether k) (FundamentalGroup.map
      (boundaryMap T (boundaryPoint_mem _ (D.tube_mem k))) _ (torusClass (1, 1) T.p T.α))))) =
      C * fibre ^ (-d) * C⁻¹ := by
    rw [D.map_tubeFibre, ← he₀, hgen₀]
    simp only [map_mul, map_inv, map_zpow, C, d]
  obtain ⟨a, ha, hsec⟩ := D.map_sectionCurve k
  have hcone : e (π (pushed (fundamentalGroupMulEquivOfPath (D.tether k) (FundamentalGroup.map
      (boundaryMap T (boundaryPoint_mem _ (D.tube_mem k))) _ (torusClass (1, 1) a (β k)))))) =
      C * periph j ^ d * C⁻¹ := by
    rw [hsec, ← hej j]
    simp only [map_mul, map_inv, map_zpow, C, d]
    rfl
  refine ⟨?_, ?_⟩
  · rw [MonoidHom.map_range, range_eq_closure_torusClass _ (a := a) (β := β k) (p := T.p)
      (α := (T.α : ℤ)) (by rw [D.tube_α]; exact ha), peripheralSubgroup, MonoidHom.map_closure,
      Set.image_pair]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    erw [hΘ, hΘ, hcone, hfib]
    rw [← conj_zpow, ← conj_zpow, show -d = ((-(D.sign k) : ℤˣ) : ℤ) from rfl,
      closure_pair_zpow_units]
  · erw [hΘ, hfib]
    rcases Int.units_eq_one_or (D.sign k) with hs | hs <;>
      simp [d, hs]

end LowDimensionalTopology.Chambers

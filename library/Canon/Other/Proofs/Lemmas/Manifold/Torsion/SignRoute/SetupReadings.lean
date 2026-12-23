import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedCores
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShiftedHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.AuxiliarySetup
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.CircleWeights
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses

/-!
# The cores and the auxiliary circle of a setup

In a setup with one knot beside the link the faces on the vertices of the carried cores and of
the carried knot are those of one of them, linking values read through the shift of the tori are
those through the shift of all tubes up to a potential, and the knot runs through the edges on
its vertices, so that the values round it add up to its linking numbers.

## Main results

* `Canon.Link.IsShiftedSetup.subcomplexes`
* `Canon.Link.IsShiftedSetup.exists_reading`
* `Canon.Link.IsShiftedSetup.exists_auxiliaryCircle`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real
open Canon.SolidTorusCore

namespace Canon.Link.IsShiftedSetup

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L U : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {δ : Fin L.numComponents → ℝ}
  {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {T : SmoothTriangulation 3 M}
  {Q : Fin L.numComponents ⊕ Fin U.numComponents → Finset (Fin T.numVertices)}
  {f : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ, ℂ)}
  {d : Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℝ → ℂ} {h g : M ≃ₜ M}
  {C : Finset (Fin T.numVertices)}

omit [T2Space M] [CompactSpace M] in
/-- Different carried circles are disjoint. -/
theorem disjoint_simplex (S : IsShiftedSetup δ ψ σ τU T Q f d h g)
    {a b : Fin L.numComponents ⊕ Fin U.numComponents} (hab : a ≠ b) :
    Disjoint (T.simplex (Q a)) (T.simplex (Q b)) := by
  have himage : ∀ a, T.simplex (Q a) =
      h '' range (fun t => coresLinkTubes δ ψ σ τU a (t, 0)) := by
    rintro (i | j)
    · simp only [coresLinkTubes, Sum.elim_inl, squeeze_zero, S.image_core]
    · simp only [coresLinkTubes, Sum.elim_inr, S.isOpenTubeFamily.core, S.image_link]
  rw [himage, himage, disjoint_image_iff h.injective, Set.disjoint_left]
  rintro _ ⟨t, rfl⟩ ⟨v, hv⟩
  exact hab (S.eq_imp b a _ _ hv).1.symm

omit [T2Space M] [CompactSpace M] in
/-- The faces on the vertices of the cores and of the knot. -/
theorem subcomplexes (S : IsShiftedSetup δ ψ σ τU T Q f d h g) (hU : U.numComponents = 1)
    (hCdef : C = Finset.univ.biUnion fun i => Q (Sum.inl i)) (u : Fin U.numComponents) :
    T.simplex C = (⋃ i, T.simplex (Q (Sum.inl i))) ∧ (∀ i, Q (Sum.inl i) ⊆ C) ∧
      Finset.univ.biUnion Q = C ∪ Q (Sum.inr u) ∧
      (∀ t ∈ T.complex.faces, t ⊆ C → ∃ i, t ⊆ Q (Sum.inl i)) ∧
      (∀ a b, ∀ t ∈ T.complex.faces, t ⊆ Q a → t ⊆ Q b → a = b) ∧
      (∀ t ∈ T.complex.faces, ¬t ⊆ C ∪ Q (Sum.inr u) ↔ ¬t ⊆ C ∧ ¬t ⊆ Q (Sum.inr u)) ∧
      ∀ t ∈ T.complex.faces, t ⊆ Q (Sum.inr u) → ¬t ⊆ C := by
  classical
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hu : ∀ j : Fin U.numComponents, j = u := fun j => Fin.ext (by
    have := j.isLt; have := u.isLt; omega)
  have hsubC : ∀ i, Q (Sum.inl i) ⊆ C := fun i => hCdef ▸
    Finset.subset_biUnion_of_mem (fun i => Q (Sum.inl i)) (Finset.mem_univ i)
  have hunion : Finset.univ.biUnion Q = C ∪ Q (Sum.inr u) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, hCdef]
    refine ⟨fun ⟨a, ha⟩ => ?_, fun hv => hv.elim (fun ⟨i, hi⟩ => ⟨_, hi⟩) fun hv => ⟨_, hv⟩⟩
    rcases a with i | j
    exacts [Or.inl ⟨i, ha⟩, Or.inr (hu j ▸ ha)]
  obtain ⟨hTC, hCface⟩ := T.simplex_biUnion_of_disjoint (fun _ _ => S.disjoint_simplex)
    S.exists_subset (Finset.univ.image Sum.inl)
  rw [Finset.image_biUnion, ← hCdef] at hTC hCface
  have hC : ∀ t ∈ T.complex.faces, t ⊆ C → ∃ i, t ⊆ Q (Sum.inl i) := fun t ht htC => by
    obtain ⟨a, ha, hta⟩ := hCface t ht htC
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨i, hta⟩
  have honly : ∀ a b, ∀ t ∈ T.complex.faces, t ⊆ Q a → t ⊆ Q b → a = b :=
    fun a b t ht ha hb => by_contra fun hab => by
      obtain ⟨v, hv⟩ := (T.complex.isRelLowerSet_faces ht).1
      have hmem : (Pi.single v 1 : Fin T.numVertices → ℝ) ∈ closedSimplex t :=
        ⟨single_mem_stdSimplex ℝ v, fun w hw =>
          Pi.single_eq_of_ne (fun e : w = v => hw (e ▸ hv)) _⟩
      have h1 : T.homeo ⟨_, mem_iUnion₂.2 ⟨t, ht, hmem⟩⟩ ∈ T.simplex (Q a) :=
        mem_image_of_mem _ (closedSimplex_mono ha hmem)
      exact Set.disjoint_left.1 (S.disjoint_simplex hab) h1
        (mem_image_of_mem _ (closedSimplex_mono hb hmem))
  refine ⟨by rw [hTC, Finset.set_biUnion_finset_image]; simp, hsubC, hunion, hC, honly,
    fun t ht => ⟨fun h₂ => ⟨fun h' => h₂ (h'.trans Finset.subset_union_left),
      fun h' => h₂ (h'.trans Finset.subset_union_right)⟩, fun ⟨h₁, h₂⟩ h' => ?_⟩,
    fun t ht htU htC => ?_⟩
  · obtain ⟨a, ha⟩ := S.exists_subset t ht (h'.trans hunion.ge)
    rcases a with i | j
    · exact h₁ (ha.trans (hsubC i))
    · obtain rfl := hu j
      exact h₂ ha
  · obtain ⟨i, hi⟩ := hC t ht htC
    exact absurd (honly _ _ t ht hi htU) Sum.inl_ne_inr

/-- Linking values read through the shift of the tori, followed by a map isotopic to the identity
off the cores, are linking values through the shift of all tubes. -/
theorem exists_reading (S : IsShiftedSetup δ ψ σ τU T Q f d h g) (hU : U.numComponents = 1)
    (gl : L.IsSurgeryGluing o τ ψ fun i q => σ i (q.1, squeeze (δ i) q.2))
    (hTC : T.simplex C = ⋃ i, T.simplex (Q (Sum.inl i)))
    {φ : M → M} (hφ : IsIsotopicToIdIn (𝓡 3) (T.simplex C)ᶜ φ)
    {e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ} (he : ∀ q, (e q : M) = φ (g (ψ q)))
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (z w : ↥(T.simplex C)ᶜ) (γ : Path z w),
      (∀ l, (γ l : M) ∈ T.simplex s) → ∀ i, W z w i =
        -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) + θ w i - θ z i) :
    ∃ (E : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
      (θ' : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ), (∀ q, (E q : M) = h (ψ q)) ∧
      ∀ s ∈ T.complex.faces, ∀ (z w : ↥(T.simplex C)ᶜ) (γ : Path z w),
        (∀ l, (γ l : M) ∈ T.simplex s) → ∀ i, W z w i =
          -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map E.symm.continuous)) +
            θ' w i - θ' z i := by
  have hcores : h '' ⋃ i, range (fun t => σ i (t, squeeze (δ i) 0)) = T.simplex C := by
    rw [hTC, Set.image_iUnion]
    simp [S.image_core, squeeze_zero]
  obtain ⟨E, hE⟩ := gl.exists_coresComplementHomeomorph h hcores
  obtain ⟨χ, hχ⟩ := L.exists_potential_of_homotopic
    (S.homotopic_symm hU gl (A := T.simplex C) (fun x hx => by
      rw [← hcores] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      exact ⟨i, (t, 0 + d (Sum.inl i) (‖(0 : ℂ)‖, t)), (S.apply_tube (Sum.inl i) t 0).symm⟩)
      hφ he hE)
  refine ⟨E, θ + χ, hE, fun s hs z w γ hγ i => ?_⟩
  have h1 : L.linkingCocycle i (Hurewicz.pathSimplex (γ.map E.symm.continuous)) =
      L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) + χ w i - χ z i := hχ γ i
  rw [hW s hs z w γ hγ i, h1]
  simp only [Pi.add_apply]
  ring

variable [ConnectedSpace M] [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  [Fintype (Σ n, Cell M n)] {cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces}}

omit [CompactSpace M] [ConnectedSpace M] in
open Classical in
/-- The knot runs once through the edges on its vertices, each from a tail to a head with its
sign, and linking values round it add up to the linking numbers. -/
theorem exists_auxiliaryCircle (S : IsShiftedSetup δ ψ σ τU T Q f d h g) (u : Fin U.numComponents)
    (gl : L.IsSurgeryGluing o τ ψ fun i q => σ i (q.1, squeeze (δ i) q.2))
    (hcell : ∀ a, (cell a).1.card = a.1 + 1 ∧
      RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1)
    (hTC : T.simplex C = ⋃ i, T.simplex (Q (Sum.inl i)))
    (hoff : ∀ b : Σ n, Cell M n, (cell b).1 ⊆ Q (Sum.inr u) → ¬(cell b).1 ⊆ C)
    (E : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ) (hE : ∀ q, (E q : M) = h (ψ q))
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (z w : ↥(T.simplex C)ᶜ) (γ : Path z w),
      (∀ l, (γ l : M) ∈ T.simplex s) → ∀ i, W z w i =
        -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map E.symm.continuous)) + θ w i - θ z i)
    {pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ}
    (hpt : ∀ b : Σ n, Cell M n, ¬(cell b).1 ⊆ C → (pt (cell b) : M) = cellCenter b.1 b.2) :
    (∀ s : Σ n, Cell M n, (cell s).1 ⊆ Q (Sum.inr u) → s.1 ≤ 1) ∧
    ∃ (tail : {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q (Sum.inr u)} // s.1.1 = 1} ≃
        {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q (Sum.inr u)} // s.1.1 = 0})
      (next : Equiv.Perm {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q (Sum.inr u)} // s.1.1 = 1})
      (_ : {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q (Sum.inr u)} // s.1.1 = 1})
      (η : {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q (Sum.inr u)} // s.1.1 = 1} → ℤˣ)
      (a b : {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q (Sum.inr u)} // s.1.1 = 1} → ℝ),
      (∀ x y, next.SameCycle x y) ∧
      (∀ v x, simplexIncidence (cell v.1.1).1 (cell x.1.1).1 =
        (if tail (next x) = v then (η x : ℤ) else 0) - if tail x = v then (η x : ℤ) else 0) ∧
      (∀ x, (η x : ℤ) = simplexIncidence (cell (tail (next x)).1.1).1 (cell x.1.1).1) ∧
      (∀ x, a x < b x ∧
        h (ψ (toSphereThree (U.curve u (a x)))) = cellCenter (tail x).1.1.1 (tail x).1.1.2 ∧
        h (ψ (toSphereThree (U.curve u (b x)))) =
          cellCenter (tail (next x)).1.1.1 (tail (next x)).1.1.2 ∧
        (∀ t ∈ Icc (a x) (b x), h (ψ (toSphereThree (U.curve u t))) ∈ T.simplex (cell x.1.1).1) ∧
        (cell (tail x).1.1).1 ⊆ (cell x.1.1).1 ∧
        (cell (tail (next x)).1.1).1 ⊆ (cell x.1.1).1) ∧
      ∀ i (hd : AreDisjointLoops (U.curve u) (L.curve i)),
        ∑ x, (W (pt (cell x.1.1)) (pt (cell (tail x).1.1)) i -
          W (pt (cell x.1.1)) (pt (cell (tail (next x)).1.1)) i) = Canon.linkingNumber hd := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hc : Continuous fun t => coresLinkTubes δ ψ σ τU (Sum.inr u) (t, 0) :=
    (continuous_iff_continuousAt.2 fun q => (isLocalDiffeomorphAt_coresLinkTubes (σ := σ)
      (δ := δ) gl S.isOpenTubeFamily S.notMem_sphereImage (Sum.inr u)
        q).contMDiffAt.continuousAt).comp (continuous_id.prodMk continuous_const)
  have hfun : (h ∘ fun t => coresLinkTubes δ ψ σ τU (Sum.inr u) (t, 0)) =
      fun t => h (ψ (toSphereThree (U.curve u t))) := funext fun t => by
    simp only [coresLinkTubes, Sum.elim_inr, S.isOpenTubeFamily.core, comp_apply]
  have hcont : Continuous fun t => h (ψ (toSphereThree (U.curve u t))) :=
    hfun ▸ h.continuous.comp hc
  have hper : Function.Periodic (fun t => h (ψ (toSphereThree (U.curve u t)))) 1 := fun t => by
    simp only [U.periodic u t]
  have hmap := exists_circleMap_of_periodic hcont hper
  obtain ⟨δU, hδU⟩ := hmap
  have hsurj : ∀ z : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = z := fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t / (2 * π), by rw [mul_div_cancel₀ t Real.two_pi_pos.ne']⟩
  have hδrange : range δU = T.simplex (Q (Sum.inr u)) := by
    rw [← S.image_link u, ← range_comp]
    refine Subset.antisymm (range_subset_iff.2 fun z => ?_)
      (range_subset_iff.2 fun t => ⟨_, hδU t⟩)
    obtain ⟨t, rfl⟩ := hsurj z
    exact ⟨t, (hδU t).symm⟩
  have hnL : ∀ t, toSphereThree (U.curve u t) ∉ L.sphereImage := fun t =>
    S.isOpenTubeFamily.core u t ▸ S.notMem_sphereImage u (t, 0)
  have hδinj : Injective δU := fun x y hxy => by
    obtain ⟨s, rfl⟩ := hsurj x
    obtain ⟨t, rfl⟩ := hsurj y
    rw [hδU, hδU] at hxy
    obtain ⟨m, hm⟩ := (U.eq_imp u u s t (toSphereThree_injective
      (gl.exterior_injective (hnL s) (hnL t) (h.injective hxy)))).2
    exact Circle.exp_eq_exp.2 ⟨-m, by rw [hm]; push_cast; ring⟩
  have hδC : ∀ z, δU z ∉ T.simplex C := fun z hz => by
    rw [hTC] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact Set.disjoint_left.1 (S.disjoint_simplex (Sum.inr_ne_inl (a := i)))
      (hδrange ▸ mem_range_self z) hi
  have hedges := SmoothTriangulation.exists_circle_edges hcell hδinj hδrange
  obtain ⟨hdeg, tail, next, e₀, η, a, b, hnext, hdU, hη, hsum, hedge⟩ := hedges
  refine ⟨hdeg, tail, next, e₀, η, a, b, hnext, hdU, hη, fun x => ?_, fun i hd => ?_⟩
  · exact ⟨(hedge x).1, (hδU _).symm.trans (hedge x).2.1, (hδU _).symm.trans (hedge x).2.2.1,
      fun t ht => hδU t ▸ (hedge x).2.2.2.1 t ht, (hedge x).2.2.2.2⟩
  · exact SmoothTriangulation.sum_linkingValues_circle hcell E hW hpt hδinj hδC hoff
      (γ := U.curve u) (fun t y hy => gl.coe_symm_eq subset_rfl E hE (hnL t)
        (hy.trans (hδU t))) i hd tail next a b hsum hedge

end Canon.Link.IsShiftedSetup

end

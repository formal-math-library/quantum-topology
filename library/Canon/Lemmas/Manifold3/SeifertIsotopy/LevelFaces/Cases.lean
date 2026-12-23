/-
The count of the faces of a level cut by two sides in spanning arcs.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Shift
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Winding

/-!
# A surface cut in spanning arcs

A closed surface has `2 m` vertices and `α · 2 m` arcs between them, with a solid torus on each
side. A face that is a disc in homology lies beside arcs of meridional cycles only, one cycle to
each, and not both sides are meridional as the Euler number is not zero. So for Euler
characteristic at least `-2` three configurations are left, each with characteristic `-2`: every
meridional cycle has its disc, and every face beside the other side has characteristic zero.

## Main definitions

* `Manifold3.SeifertIsotopy.HasCircleMap`: a map to the circle of non-zero degree on a side.
* `Manifold3.SeifertIsotopy.IsMeridianDiscSide`: a side with a disc at each cycle.

## Main results

* `Manifold3.SeifertIsotopy.exists_adjacent_face`
* `Manifold3.SeifertIsotopy.spanning_faces`
-/

noncomputable section

open Set Function Topology Filter Port Surface AlgebraicTopology
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

variable {S : Type} [TopologicalSpace S] {M : Type*} [TopologicalSpace M]
  {n : ℕ} {j : C(S, M)} {P : Finset S} {c : ZMod n → C(I, S)} {U : Set M}
  {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh q t : ℤ}

/-- A map of the surface less the graph to the circle of degree not zero on the solid torus. -/
def HasCircleMap (j : C(S, M)) (G : Set S) (Φ : C(SolidTorus, M)) : Prop :=
  ∃ (g : S → Circle) (m : ℤ) (R : SolidTorus → ℝ), ContinuousOn g Gᶜ ∧ m ≠ 0 ∧
    ContinuousOn R openSolidTorus ∧ ∀ (x : Cover) (z : S), coverMap x ∈ openSolidTorus →
      j z = Φ (coverMap x) → g z = Circle.exp (m * x.1 + R (coverMap x))

/-- Every face beside the side is a disc in homology, one for each cycle of the shift. -/
def IsMeridianDiscSide (j : C(S, M)) (G : Set S) (Φ : C(SolidTorus, M)) (b : ℤ → C(I, Cover))
    (sh : ℤ) (n : ℕ) : Prop :=
  ∀ (l l' : ℤ) (y y' : S), IsAdjacentFace j Φ b l (connectedComponentIn Gᶜ y) →
    IsAdjacentFace j Φ b l' (connectedComponentIn Gᶜ y') →
    eulerCharacteristic ↥(connectedComponentIn Gᶜ y) = 1 ∧
      (connectedComponentIn Gᶜ y = connectedComponentIn Gᶜ y' →
        ∃ i a : ℤ, l' = l + i * sh + a * n)

/-- An integer off by a multiple of the number of cycles is in the same cycle. -/
theorem IsShiftCycle.exists_eq_add {N : ℕ} {s : ℤ} {k d : ℕ} {jc : ℤ}
    (hc : IsShiftCycle N s k d jc) {l l' : ℤ} (h : (d : ℤ) ∣ l' - l) :
    ∃ i a : ℤ, l' = l + i * s + a * N := by
  obtain ⟨e, he⟩ := h
  obtain ⟨u, v, huv⟩ := hc.isCoprime
  refine ⟨e * u, e * v, ?_⟩
  have hN : (k : ℤ) * d = N := by exact_mod_cast hc.mul_eq
  linear_combination he + (e * u) * (-hc.eq_mul) + (e * v) * hN - (d : ℤ) * e * huv

namespace IsGraphSide

variable [T2Space M] [T2Space S] [NeZero n] (h : IsGraphSide j P c U Φ b sh q t)
  (hP : IsArcGraph P c) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, c l 0 = v)
include h hP hj hends

/-- The arcs of one cycle have one face beside them. -/
theorem isAdjacentFace_cycle {l : ℤ} {y : S}
    (hf : IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y)) (i a : ℤ) :
    IsAdjacentFace j Φ b (l + i * sh + a * n) (connectedComponentIn (graph P c)ᶜ y) := by
  have back : ∀ {s : ℤ}, (∀ l y, IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y) →
      IsAdjacentFace j Φ b (l + s) (connectedComponentIn (graph P c)ᶜ y)) →
      ∀ (i l : ℤ) (y : S), IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y) →
        IsAdjacentFace j Φ b (l + i * s) (connectedComponentIn (graph P c)ᶜ y) := by
    intro s hs i l y hy
    induction i using Int.induction_on with
    | zero => simpa using hy
    | succ i ih =>
      rw [add_mul, one_mul, ← add_assoc]
      exact hs _ _ ih
    | pred i ih =>
      obtain ⟨y', -, hy'⟩ := h.exists_isAdjacentFace hP hj hends (l + (-(i : ℤ) - 1) * s)
      have := hs _ _ hy'
      rw [show l + (-(i : ℤ) - 1) * s + s = l + -(i : ℤ) * s by ring] at this
      rwa [h.isAdjacentFace_unique hP hj hends ih this]
  exact back (fun _ _ hy => h.isAdjacentFace_add hy) a _ _
    (back (fun _ _ hy => h.isAdjacentFace_next hP hj hends hy) i _ _ hf)

variable {k d : ℕ} {jc : ℤ}

/-- A disc in homology beside an arc makes the side meridional. -/
theorem winding_eq_zero_of_disc (hc : IsShiftCycle n sh k d jc)
    (hg : HasCircleMap j (graph P c) Φ) {l : ℤ} {y : S}
    (hf : IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y))
    (hlog : ∀ g : C(↥(connectedComponentIn (graph P c)ᶜ y), Circle),
      ∃ L : C(↥(connectedComponentIn (graph P c)ᶜ y), ℝ), ∀ x, Circle.exp (L x) = g x) :
    q * jc + t * k = 0 := by
  obtain ⟨g, m, R, hgc, hm, hR, hgx⟩ := hg
  obtain ⟨L, hL⟩ := hlog ⟨fun z => g z,
    (hgc.mono (connectedComponentIn_subset _ _)).comp_continuous continuous_subtype_val fun z => z.2⟩
  refine h.winding_eq_zero hP hj hends rfl hf g hm hR hgx L hL (k := k) (jc := jc) ?_
  have hN : (k : ℤ) * d = n := by exact_mod_cast hc.mul_eq
  rw [hc.eq_mul, ← mul_assoc, hN]

open Classical in
/-- A set of faces beside the side, each of them different, has a cycle for each of them, and if
it has as many as there are cycles it is all faces beside the side, one to a cycle. -/
theorem card_le_cycles (hc : IsShiftCycle n sh k d jc) (hd : 0 < d) (D : Finset (Set S))
    (hDface : ∀ f ∈ D, ∃ y, f = connectedComponentIn (graph P c)ᶜ y)
    (hadj : ∀ f ∈ D, ∃ l, IsAdjacentFace j Φ b l f) :
    D.card ≤ d ∧ (D.card = d → ∀ (l l' : ℤ) (y y' : S),
      IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y) →
      IsAdjacentFace j Φ b l' (connectedComponentIn (graph P c)ᶜ y') →
      connectedComponentIn (graph P c)ᶜ y ∈ D ∧
        (connectedComponentIn (graph P c)ᶜ y = connectedComponentIn (graph P c)ᶜ y' →
          ∃ i a : ℤ, l' = l + i * sh + a * n)) := by
  choose! L hL using hadj
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  let res : Set S → ℕ := fun f => (L f % d).toNat
  -- a face is fixed by the class of one of its arcs
  have hcl : ∀ f ∈ D, ∀ (l : ℤ) (y : S),
      IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y) → (d : ℤ) ∣ l - L f →
      connectedComponentIn (graph P c)ᶜ y = f := by
    intro f hf l y hy hdvd
    obtain ⟨i, a, rfl⟩ := hc.exists_eq_add hdvd
    obtain ⟨y₀, rfl⟩ := hDface f hf
    exact h.isAdjacentFace_unique hP hj hends hy (h.isAdjacentFace_cycle hP hj hends (hL _ hf) i a)
  have hres : ∀ f ∈ D, res f ∈ Finset.range d := fun f _ => Finset.mem_range.2 (by
    simp only [res]
    have := Int.emod_lt_of_pos (L f) hdZ
    have := Int.emod_nonneg (L f) hdZ.ne'
    omega)
  have hinj : Set.InjOn res ↑D := fun f hf f' hf' he => by
    obtain ⟨y, rfl⟩ := hDface f hf
    refine hcl f' hf' _ y (hL _ hf) ?_
    have h1 := Int.emod_nonneg (L (connectedComponentIn (graph P c)ᶜ y)) hdZ.ne'
    have h2 := Int.emod_nonneg (L f') hdZ.ne'
    refine Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 ?_)
    simp only [res] at he
    omega
  have hle : D.card ≤ d := by
    simpa using Finset.card_le_card_of_injOn res hres hinj
  refine ⟨hle, fun heq l l' y y' hy hy' => ?_⟩
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (fun f _ => res f) hres
    (fun f f' hf hf' he => hinj hf hf' he) (by simp [heq])
  have hfind : ∀ l : ℤ, ∃ f ∈ D, (d : ℤ) ∣ l - L f := fun l => by
    obtain ⟨f, hf, he⟩ := hsurj (l % d).toNat (Finset.mem_range.2 (by
      have := Int.emod_lt_of_pos l hdZ
      have := Int.emod_nonneg l hdZ.ne'
      omega))
    refine ⟨f, hf, Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 ?_)⟩
    have := Int.emod_nonneg l hdZ.ne'
    have := Int.emod_nonneg (L f) hdZ.ne'
    simp only [res] at he
    omega
  obtain ⟨f, hf, hlf⟩ := hfind l
  obtain ⟨f', hf', hlf'⟩ := hfind l'
  have e1 := hcl f hf l y hy hlf
  refine ⟨e1 ▸ hf, fun he => hc.exists_eq_add ?_⟩
  have e2 := hcl f' hf' l' y' hy' hlf'
  rw [e1, e2] at he
  subst he
  have := dvd_sub hlf' hlf
  rwa [sub_sub_sub_cancel_right] at this

end IsGraphSide

variable [T2Space M] [T2Space S] {U' : Set M} {Φ' : C(SolidTorus, M)} {b' : ℤ → C(I, Cover)}
  {sh' q' t' : ℤ}

/-- A face that reaches the graph from inside a side lies beside an arc on that side. -/
theorem IsGraphSide.exists_isAdjacentFace_of_mem_closure [NeZero n]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (h : IsGraphSide j P c U Φ b sh q t)
    (hP : IsArcGraph P c) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, c l 0 = v)
    (hU' : IsOpen U') (hUU : Disjoint U U') (hcov : ∀ y ∈ graph P c, ∀ᶠ z in 𝓝 y,
      j z ∈ U ∪ U' ∨ z ∈ graph P c)
    {x y : S} (hyG : y ∈ graph P c)
    (hy : y ∈ closure (connectedComponentIn (graph P c)ᶜ x ∩ j ⁻¹' U)) :
    ∃ l, IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ x) := by
  set f := connectedComponentIn (graph P c)ᶜ x
  obtain ⟨e₀, k, hfan₀, he₀, -, hP₀⟩ := hP.fan y hyG
  obtain ⟨e, hfan, hee, heU, -, hrad⟩ := hfan₀.exists_subset
    (U := {z | j z ∈ U ∪ U' ∨ z ∈ graph P c}) (by rw [he₀]; exact hcov y hyG)
  have hk := hfan.two_le
  obtain ⟨_, ⟨z, rfl⟩, hz, hzU⟩ := mem_closure_iff.1 hy _ hfan.isOpenEmbedding.isOpen_range
    ⟨0, hee.trans he₀⟩
  have hzG : e z ∉ graph P c := connectedComponentIn_subset _ x hz
  obtain ⟨u, hu, hzu⟩ := exists_mem_sector hk fun hs => hzG ((hfan.mem_iff z).2 hs)
  have hsub : e '' sector k u ⊆ f := (hfan.sector_subset_face hu hzu).trans
    (connectedComponentIn_eq hz).ge
  -- the end point of the ray is inside an arc
  have hu0 := ne_zero_of_pow_eq_one (by omega : k ≠ 0) hu
  have heuG : e u ∈ graph P c := (hfan.mem_iff u).2 (by simp [Surface.star, hu])
  have heuP : e u ∉ P := fun hh => by
    obtain ⟨r, hr, hru⟩ := hrad u
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') hu0 (hP₀ _ (hru ▸ hh))
  obtain ⟨l, s, hs⟩ := mem_iUnion.1 (heuG.resolve_left heuP)
  have hs0 : 0 < s := lt_of_le_of_ne s.2.1 fun h0 => heuP (by
    rw [← hs, ← h0]
    exact (hP.ends l).1)
  have hs1 : s < 1 := lt_of_le_of_ne s.2.2 fun h1 => heuP (by
    rw [← hs, h1]
    exact (hP.ends l).2)
  rw [← ZMod.intCast_zmod_cast l] at hs
  have hsec : j '' (e '' sector k u) ⊆ U ∪ U' := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact (heU (mem_range_self w)).resolve_right fun hG =>
      notMem_star_of_mem_sector hk hu hw ((hfan.mem_iff w).1 hG)
  have hV : j '' (e '' sector k u) ⊆ U :=
    (((convex_sector k u).isPreconnected.image e
      hfan.isOpenEmbedding.continuous.continuousOn).image j
      j.continuous.continuousOn).subset_left_of_subset_union h.isOpen hU' hUU hsec
        ⟨j (e z), mem_image_of_mem j (mem_image_of_mem e hzu), hzU⟩
  refine ⟨(l.cast : ℤ), h.isAdjacentFace_of_mem_closure hP hj hends hs0 hs1 ?_⟩
  rw [hs]
  have hmono : e '' sector k u ⊆ f ∩ j ⁻¹' U := fun w hw =>
    ⟨hsub hw, hV (mem_image_of_mem j hw)⟩
  exact closure_mono hmono (image_closure_subset_closure_image hfan.isOpenEmbedding.continuous
    (mem_image_of_mem e (mem_closure_sector hk hu)))

/-- Near the graph a face beside no arc of the other side is in the first. -/
theorem IsGraphSide.eventually_mem_of_forall_not_isAdjacentFace [NeZero n]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (h : IsGraphSide j P c U Φ b sh q t)
    (hP : IsArcGraph P c) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, c l 0 = v)
    (hU' : IsOpen U') (hUU : Disjoint U U') (hcov : ∀ y ∈ graph P c, ∀ᶠ z in 𝓝 y,
      j z ∈ U ∪ U' ∨ z ∈ graph P c)
    {x : S} (hno : ∀ l, ¬IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ x)) :
    ∀ z ∈ graph P c, ∀ᶠ w in 𝓝 z, w ∈ connectedComponentIn (graph P c)ᶜ x → j w ∈ U' := by
  intro z hz
  by_contra hne
  refine not_exists.2 hno (h.exists_isAdjacentFace_of_mem_closure hP hj hends hU' hUU hcov hz
    (mem_closure_iff_nhds.2 fun N hN => ?_))
  obtain ⟨w, hw, hwN, hwc⟩ :=
    ((Filter.not_eventually.1 hne).and_eventually (inter_mem hN (hcov z hz))).exists
  obtain ⟨hwf, hwU'⟩ := Classical.not_imp.1 hw
  exact ⟨w, hwN, hwf, (hwc.resolve_right (connectedComponentIn_subset _ x hwf)).resolve_right hwU'⟩

/-- **Each face lies beside an arc on one of the two sides.** -/
theorem exists_adjacent_face [NeZero n] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (h : IsGraphSide j P c U Φ b sh q t) (h' : IsGraphSide j P c U' Φ' b' sh' q' t')
    (hP : IsArcGraph P c) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, c l 0 = v)
    (hUU : Disjoint U U') (hcov : ∀ y ∈ graph P c, ∀ᶠ z in 𝓝 y,
      j z ∈ U ∪ U' ∨ z ∈ graph P c)
    (hmeet : ∀ x, (connectedComponent x ∩ graph P c).Nonempty) {x : S} (hx : x ∈ (graph P c)ᶜ) :
    ∃ l, IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ x) ∨
      IsAdjacentFace j Φ' b' l (connectedComponentIn (graph P c)ᶜ x) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hU : IsOpen (graph P c)ᶜ := isClosed_graph.isOpen_compl
  set f := connectedComponentIn (graph P c)ᶜ x
  obtain ⟨y, hy, hyG⟩ : (closure f ∩ graph P c).Nonempty := by
    by_contra hne
    have hcl : IsClosed f := closure_subset_iff_isClosed.1 fun y hy =>
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx)) (fun w hw hw' => hne ⟨w, hw, hw'⟩) hy
    obtain ⟨w, hw, hwG⟩ := hmeet x
    exact connectedComponentIn_subset _ x (IsClopen.connectedComponent_subset
      ⟨hcl, hU.connectedComponentIn⟩ (mem_connectedComponentIn hx) hw) hwG
  have hy' : y ∈ closure (f ∩ j ⁻¹' U ∪ f ∩ j ⁻¹' U') := by
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨w, ⟨hwN, hw⟩, hwf⟩ := mem_closure_iff_nhds.1 hy _ (inter_mem hN (hcov y hyG))
    have := hw.resolve_right (connectedComponentIn_subset _ x hwf)
    exact ⟨w, hwN, this.imp (fun h => ⟨hwf, h⟩) fun h => ⟨hwf, h⟩⟩
  rw [closure_union] at hy'
  rcases hy' with hy' | hy'
  · exact (h.exists_isAdjacentFace_of_mem_closure hP hj hends h'.isOpen hUU hcov hyG hy').imp
      fun _ => Or.inl
  · exact (h'.exists_isAdjacentFace_of_mem_closure hP hj hends h.isOpen hUU.symm
      (fun y hy => (hcov y hy).mono fun z hz => hz.imp_left Or.symm) hyG hy').imp fun _ => Or.inr

variable {α m : ℕ} {c : ZMod (α * (2 * m)) → C(I, S)} {cX cY τ : ℤ} {qX qY : ℕ} {tX tY : ℤ}

open Classical in
/-- The configurations when the first side is meridional. -/
theorem spanning_faces_meridional [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [NeZero (α * (2 * m))]
    (hX : IsGraphSide j P c U Φ b (τ + (2 * m : ℕ) * cX) qX tX)
    (hY : IsGraphSide j P c U' Φ' b' (τ + (2 * m : ℕ) * cY) qY tY)
    (hP : IsArcGraph P c) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, c l 0 = v)
    (hUU : Disjoint U U') (hcov : ∀ y ∈ graph P c, ∀ᶠ z in 𝓝 y,
      j z ∈ U ∪ U' ∨ z ∈ graph P c)
    (hmeet : ∀ x, (connectedComponent x ∩ graph P c).Nonempty)
    (hgX : HasCircleMap j (graph P c) Φ) (hgY : HasCircleMap j (graph P c) Φ')
    (hα : 3 ≤ α) (hm : 0 < m) (hτ : Even τ) (hqX : 2 ≤ qX) (hqY : 0 < qY)
    (hqtX : IsCoprime (qX : ℤ) tX) (hqtY : IsCoprime (qY : ℤ) tY)
    (he : (cX - cY) * qX * qY + α * (tX * qY - tY * qX) ≠ 0)
    {F : Finset (Set S)} (hF : ∀ f ∈ F, ∃ x ∈ (graph P c)ᶜ, f = connectedComponentIn (graph P c)ᶜ x)
    (hFall : ∀ x ∈ (graph P c)ᶜ, connectedComponentIn (graph P c)ᶜ x ∈ F)
    (hle : ∀ f ∈ F, eulerCharacteristic ↥f ≤ 1)
    (hsum : eulerCharacteristic S - (2 * m : ℕ) + (α * (2 * m) : ℕ) =
      ∑ f ∈ F, eulerCharacteristic ↥f)
    (hlog : ∀ f ∈ F, eulerCharacteristic ↥f = 1 → ∀ g : C(↥(f : Set S), Circle),
      ∃ L : C(↥(f : Set S), ℝ), ∀ x, Circle.exp (L x) = g x)
    (hχ : -2 ≤ eulerCharacteristic S) {f₀ : Set S} (hf₀ : f₀ ∈ F) {l₀ : ℤ}
    (hf₀1 : eulerCharacteristic ↥f₀ = 1) (hl₀ : IsAdjacentFace j Φ b l₀ f₀) :
    ((α = 4 ∧ qX = 2 ∧ m = 1) ∨ (α = 3 ∧ qX = 2 ∧ m = 2) ∨ (α = 3 ∧ qX = 3 ∧ m = 1)) ∧
      eulerCharacteristic S = -2 ∧
      (qX : ℤ) * (τ + (2 * m : ℕ) * cX) = -((α * (2 * m) : ℕ) * tX) ∧
      IsMeridianDiscSide j (graph P c) Φ b (τ + (2 * m : ℕ) * cX) (α * (2 * m)) ∧
      ∀ (l : ℤ) (y : S), IsAdjacentFace j Φ' b' l (connectedComponentIn (graph P c)ᶜ y) →
        eulerCharacteristic ↥(connectedComponentIn (graph P c)ᶜ y) = 0 := by
  have hn : 0 < α * (2 * m) := by positivity
  obtain ⟨k, d, jc, hk, hd, hc⟩ := exists_shiftCycle hn (τ + (2 * m : ℕ) * cX)
  obtain ⟨k', d', jc', hk', -, hc'⟩ := exists_shiftCycle hn (τ + (2 * m : ℕ) * cY)
  obtain ⟨x₀, -, rfl⟩ := hF f₀ hf₀
  have hwX := hX.winding_eq_zero_of_disc hP hj hends hc hgX hl₀ (hlog _ hf₀ hf₀1)
  obtain ⟨rfl, hjc⟩ := hc.eq_of_winding_eq_zero hk (q := qX) (by omega) hqtX hwX
  have hwY : (qY : ℤ) * jc' + tY * k' ≠ 0 := fun hw =>
    he (euler_eq_zero_of_meridional (by omega) hc hc' hk hk' (by omega) hqY hqtX hqtY hwX hw)
  -- the discs are on the first side
  have hnoY : ∀ (l : ℤ) (y : S), connectedComponentIn (graph P c)ᶜ y ∈ F →
      eulerCharacteristic ↥(connectedComponentIn (graph P c)ᶜ y) = 1 →
      ¬IsAdjacentFace j Φ' b' l (connectedComponentIn (graph P c)ᶜ y) := fun l y hy h1 hl =>
    hwY (hY.winding_eq_zero_of_disc hP hj hends hc' hgY hl (hlog _ hy h1))
  set D := F.filter fun f : Set S => eulerCharacteristic ↥f = 1 with hD
  obtain ⟨hDd, hfull⟩ := hX.card_le_cycles hP hj hends hc hd D
    (fun f hf => (hF f (Finset.mem_filter.1 hf).1).imp fun _ h => h.2) fun f hf => by
      obtain ⟨hfF, hf1⟩ := Finset.mem_filter.1 hf
      obtain ⟨x, hx, rfl⟩ := hF f hfF
      obtain ⟨l, hl | hl⟩ := exists_adjacent_face hX hY hP hj hends hUU hcov hmeet hx
      · exact ⟨l, hl⟩
      · exact absurd hl (hnoY l x hfF hf1)
  have hbound : ∑ f ∈ F, eulerCharacteristic ↥f ≤ D.card := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun f hf => ?_
    have := hle f hf
    split_ifs with h1 <;> push_cast <;> omega
  have hle' : eulerCharacteristic S ≤ 2 * m - α * (2 * m) + D.card := by
    push_cast at hsum
    linarith
  obtain ⟨hcases, hDeq, hS, hDe⟩ := spanning_meridional_cases hα hm hc
    (by simpa [parity_simps] using hτ) hqX hDd hχ hle'
  refine ⟨hcases, hS, ?_, fun l l' y y' hy hy' => ?_, fun l y hy => ?_⟩
  · have hN : (k : ℤ) * d = (α * (2 * m) : ℕ) := by exact_mod_cast hc.mul_eq
    linear_combination (k : ℤ) * hc.eq_mul + (d : ℤ) * k * hjc - tX * hN
  · obtain ⟨h1, h2⟩ := hfull hDeq l l' y y' hy hy'
    exact ⟨(Finset.mem_filter.1 h1).2, h2⟩
  · obtain ⟨z, hz, hyz⟩ : ∃ z ∈ (graph P c)ᶜ,
        connectedComponentIn (graph P c)ᶜ y = connectedComponentIn (graph P c)ᶜ z := by
      have := hY.neBot_sideTrace hP hj hends l 0
      obtain ⟨x, z, hz, -⟩ := (hy 0).exists
      exact ⟨z, connectedComponentIn_subset _ _ hz, connectedComponentIn_eq hz⟩
    have hyF : connectedComponentIn (graph P c)ᶜ y ∈ F := hyz ▸ hFall z hz
    -- equality everywhere in the count
    have hne : eulerCharacteristic ↥(connectedComponentIn (graph P c)ᶜ y) ≠ 1 :=
      fun h1 => hnoY l y hyF h1 hy
    have htight : ∑ f ∈ F, eulerCharacteristic ↥f = ∑ f ∈ F, if eulerCharacteristic ↥f = 1 then (1 : ℤ) else 0 := by
      refine le_antisymm (Finset.sum_le_sum fun f hf => ?_) ?_
      · have := hle f hf
        split_ifs with h1 <;> omega
      · rw [← hsum, ← Finset.natCast_card_filter, hS]
        push_cast at hDe ⊢
        rw [← hD]
        linarith
    have := (Finset.sum_eq_sum_iff_of_le fun f hf => by
      have := hle f hf
      split_ifs with h1 <;> omega).1 htight _ hyF
    rwa [if_neg hne] at this

open Classical in
/-- **A closed surface of Euler characteristic at least `-2` cut in spanning arcs.** One of the
sides is meridional, in one of three configurations; the surface then has Euler characteristic
`-2`, the meridional side has a disc at each cycle, `q` arcs to one that winds zero times, and the
other side faces of characteristic zero. -/
theorem spanning_faces [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [NeZero (α * (2 * m))]
    (hX : IsGraphSide j P c U Φ b (τ + (2 * m : ℕ) * cX) qX tX)
    (hY : IsGraphSide j P c U' Φ' b' (τ + (2 * m : ℕ) * cY) qY tY)
    (hP : IsArcGraph P c) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, c l 0 = v)
    (hUU : Disjoint U U') (hcov : ∀ y ∈ graph P c, ∀ᶠ z in 𝓝 y,
      j z ∈ U ∪ U' ∨ z ∈ graph P c)
    (hmeet : ∀ x, (connectedComponent x ∩ graph P c).Nonempty)
    (hgX : HasCircleMap j (graph P c) Φ) (hgY : HasCircleMap j (graph P c) Φ')
    (hcard : P.card = 2 * m) {N : ℕ} (hS : IsHomologyFinite S N)
    (hα : 3 ≤ α) (hm : 0 < m) (hτ : Even τ) (hqX : 2 ≤ qX) (hqY : 2 ≤ qY)
    (hqtX : IsCoprime (qX : ℤ) tX) (hqtY : IsCoprime (qY : ℤ) tY)
    (he : (cX - cY) * qX * qY + α * (tX * qY - tY * qX) ≠ 0)
    (hχ : -2 ≤ eulerCharacteristic S) :
    eulerCharacteristic S = -2 ∧
      ((((α = 4 ∧ qX = 2 ∧ m = 1) ∨ (α = 3 ∧ qX = 2 ∧ m = 2) ∨ (α = 3 ∧ qX = 3 ∧ m = 1)) ∧
        (qX : ℤ) * (τ + (2 * m : ℕ) * cX) = -((α * (2 * m) : ℕ) * tX) ∧
        IsMeridianDiscSide j (graph P c) Φ b (τ + (2 * m : ℕ) * cX) (α * (2 * m)) ∧
        ∀ (l : ℤ) (y : S), IsAdjacentFace j Φ' b' l (connectedComponentIn (graph P c)ᶜ y) →
          eulerCharacteristic ↥(connectedComponentIn (graph P c)ᶜ y) = 0) ∨
      (((α = 4 ∧ qY = 2 ∧ m = 1) ∨ (α = 3 ∧ qY = 2 ∧ m = 2) ∨ (α = 3 ∧ qY = 3 ∧ m = 1)) ∧
        (qY : ℤ) * (τ + (2 * m : ℕ) * cY) = -((α * (2 * m) : ℕ) * tY) ∧
        IsMeridianDiscSide j (graph P c) Φ' b' (τ + (2 * m : ℕ) * cY) (α * (2 * m)) ∧
        ∀ (l : ℤ) (y : S), IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y) →
          eulerCharacteristic ↥(connectedComponentIn (graph P c)ᶜ y) = 0)) := by
  obtain ⟨F, hF, hFall, hle, hsum, hlog⟩ := hP.exists_faces hS hmeet
  rw [hcard, ZMod.card] at hsum
  obtain ⟨f, hfF, hf1⟩ : ∃ f ∈ F, eulerCharacteristic ↥f = 1 := by
    by_contra! hne
    have h0 : ∑ f ∈ F, eulerCharacteristic ↥f ≤ 0 := Finset.sum_nonpos fun f hf => by
      have := hle f hf
      have := hne f hf
      omega
    have := spanning_lt_neg_two hα hm
    push_cast at hsum
    linarith
  obtain ⟨x, hx, rfl⟩ := hF f hfF
  obtain ⟨l, hl | hl⟩ := exists_adjacent_face hX hY hP hj hends hUU hcov hmeet hx
  · obtain ⟨h1, h2, h3⟩ := spanning_faces_meridional hX hY hP hj hends hUU hcov hmeet hgX hgY hα hm hτ
      hqX (by omega) hqtX hqtY he hF hFall hle hsum hlog hχ hfF hf1 hl
    exact ⟨h2, Or.inl ⟨h1, h3⟩⟩
  · obtain ⟨h1, h2, h3⟩ := spanning_faces_meridional hY hX hP hj hends hUU.symm
      (fun y hy => (hcov y hy).mono fun z hz => hz.imp_left Or.symm) hmeet hgY hgX hα hm hτ hqY
      (by omega) hqtY hqtX (fun h0 => he (by linear_combination -h0)) hF hFall hle hsum hlog hχ hfF
      hf1 hl
    exact ⟨h2, Or.inr ⟨h1, h3⟩⟩

end Manifold3.SeifertIsotopy

end

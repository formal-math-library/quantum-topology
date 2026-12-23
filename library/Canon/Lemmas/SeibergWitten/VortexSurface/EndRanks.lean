/-
The ends of the surfaces of a current in the order of the closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.EndMultiplicities
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitAction
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitEnds

/-!
# The order of the ends

The surfaces of a rigid current are its curve and cylinders over closed orbits. We number their ends
in the order of the closed orbits. At each side a hyperbolic orbit has at most one end, and these
ends are those of the generators.

## Main result

* `SeibergWitten.VortexSurface.exists_ranks`
-/

open EmbeddedContact FarFloer.Taubes Function Manifold3 Set
open SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The elements of a finite set can be numbered in the order of the values of a function. -/
private theorem exists_list_precedes {β γ : Type*} (o : LinearOrder γ) (f : β → γ) (s : Finset β) :
    ∃ (l : List β) (r : β → ℕ), (∀ a, a ∈ l ↔ a ∈ s) ∧ l.Pairwise (fun a b => r a < r b) ∧
      InjOn r s ∧ ∀ a ∈ s, ∀ b ∈ s, r a ≤ r b → Precedes o (f a) (f b) := by
  classical
  let q (a b : β) : Prop := Precedes o (f a) (f b)
  have h1 : Std.Total q := ⟨fun a b => o.le_total _ _⟩
  have h2 : IsTrans β q := ⟨fun a b c => o.le_trans _ _ _⟩
  let l := s.toList.insertionSort q
  have h3 (a : β) : a ∈ l ↔ a ∈ s := (s.toList.perm_insertionSort q).mem_iff.trans s.mem_toList
  have h4 : l.Nodup := (s.toList.perm_insertionSort q).nodup_iff.2 s.nodup_toList
  have h5 : l.Pairwise q := s.toList.pairwise_insertionSort q
  have h6 {a b : β} (ha : a ∈ s) : l.idxOf a = l.idxOf b ↔ a = b := List.idxOf_inj ((h3 a).2 ha)
  refine ⟨l, fun a => l.idxOf a, h3, List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_,
    fun a ha b _ h => (h6 ha).1 h, fun a ha b hb h => ?_⟩
  · simpa only [h4.idxOf_getElem]
  · rcases h.eq_or_lt with h | h
    · exact (h6 ha).1 h ▸ o.le_refl _
    · have h7 := List.pairwise_iff_getElem.1 h5 _ _ (List.idxOf_lt_length_of_mem ((h3 a).2 ha))
        (List.idxOf_lt_length_of_mem ((h3 b).2 hb)) h
      rwa [List.getElem_idxOf, List.getElem_idxOf] at h7

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}

/-- **The order of the ends** of the surfaces of a current: they can be numbered in the order of the
closed orbits. At each side a hyperbolic orbit has at most one end, and the lists of these ends are
those of the hyperbolic orbits of the generators. -/
theorem exists_ranks (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v))
    {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T} (k : Fin R.card) {n : ℕ}
    {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} {i : Fin n → ι}
    (hG : ∀ j, ∃ p q, IsOrbitGraph (G j) (T (i j))
      (framedLoop (T (i j)).period 0 1 fun t => R.flow (i j) (1, t)) p q)
    (N : OrbitEnds (Fin.cons ((R.current k).toNormalGraph hα hJ hX) G :
      Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition) T)
    (hNo : N.orbit = onSum (.refl _) (Fin.cases (R.current k).orbit fun j _ => i j))
    (hNc : N.cover = onSum (.refl _) (Fin.cases (R.current k).cover fun _ _ => 1))
    (hi : Injective i) (hr : ∀ j, j ∈ range i ↔ (R.current k).rest (T j).orbit ≠ 0) :
    let G' : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition :=
      Fin.cons ((R.current k).toNormalGraph hα hJ hX) G
    let σ : (graphsCurve G').Domain → ℤˣ := onSum (.refl _) fun j => (G' j).side
    let p₀ := (graphsCurve G').punctures
    ∃ (rk : (graphsCurve G').Domain → ℕ) (q : ℤˣ → List (graphsCurve G').Domain),
      InjOn rk p₀ ∧ (∀ p ∈ p₀, ∀ q ∈ p₀, rk p ≤ rk q →
        Precedes d.order (T (N.orbit p)).orbit (T (N.orbit q)).orbit) ∧
      (∀ p ∈ p₀, (T (N.orbit p)).shear ≠ 0 → N.cover p = 1 ∧
        ∀ q ∈ p₀, σ q = σ p → N.orbit q = N.orbit p → q = p) ∧
      (∀ τ, (q τ).Pairwise (fun p p' => rk p < rk p') ∧
        ∀ p, p ∈ q τ ↔ p ∈ p₀ ∧ σ p = τ ∧ (T (N.orbit p)).shear ≠ 0) ∧
      ∀ l : ℤˣ → List ι,
        (∀ τ, (l τ).Pairwise (fun i j => (T i).orbit ≠ (T j).orbit ∧
          Precedes d.order (T i).orbit (T j).orbit) ∧ ∀ i, i ∈ l τ ↔ (T i).shear ≠ 0 ∧
            (if τ = 1 then R.upper k else R.lower k).1.1 (T i).orbit ≠ 0) →
        ∀ τ, (q τ).map N.orbit = l τ := by
  classical
  intro G' σ p₀
  let C := R.current k
  let E (s : ℤˣ) (i : ι) : Finset C.curve.Domain :=
    {z ∈ C.curve.punctures | C.side z = s ∧ (T (C.orbit z)).orbit = (T i).orbit}
  have hE (s : ℤˣ) (i : ι) : (if s = 1 then R.upper k else R.lower k).1.1 (T i).orbit =
      ∑ z ∈ E s i, C.cover z + C.rest (T i).orbit := by
    rw [C.sum_cover_add_rest hα]
    split_ifs <;> rfl
  have hinj := injective_orbit hP.isFlatBelow.disjoint
  have hcyl (j : Fin n) (s : ℤˣ) : ∃ w ∈ (G j).curve.punctures, (G j).side w = s ∧
      ∀ w' ∈ (G j).curve.punctures, (G j).side w' = s → w' = w := by
    obtain ⟨p, q, h⟩ := hG j
    have h1 (w : (G j).curve.Domain) : w ∈ (G j).curve.punctures ↔ w = p ∨ w = q :=
      Set.ext_iff.1 h.punctures_eq w
    obtain ⟨h2, h3⟩ := h.side_eq
    obtain rfl | rfl := Int.units_eq_one_or s
    · refine ⟨p, (h1 p).2 (.inl rfl), h2, fun w hw hs => ((h1 w).1 hw).resolve_right ?_⟩
      rintro rfl
      simp [h3] at hs
    · refine ⟨q, (h1 q).2 (.inr rfl), h3, fun w hw hs => ((h1 w).1 hw).resolve_left ?_⟩
      rintro rfl
      simp [h2] at hs
  have hN0 (z : C.curve.Domain) : N.orbit ⟨0, z⟩ = C.orbit z := congrFun hNo ⟨0, z⟩
  have hN1 (j : Fin n) (z : (G j).curve.Domain) : N.orbit ⟨j.succ, z⟩ = i j :=
    congrFun hNo ⟨j.succ, z⟩
  have hp0 (j : Fin (n + 1)) (z : (G' j).curve.Domain) :
      (⟨j, z⟩ : (graphsCurve G').Domain) ∈ p₀ ↔ z ∈ (G' j).curve.punctures :=
    Finset.mem_sigma.trans (and_iff_right (Finset.mem_univ _))
  have hcases (p : (graphsCurve G').Domain) (hp : p ∈ p₀) :
      (∃ z ∈ C.curve.punctures, p = ⟨0, z⟩ ∧ N.orbit p = C.orbit z ∧ N.cover p = C.cover z ∧
        σ p = C.side z) ∨ ∃ j, ∃ w ∈ (G j).curve.punctures, p = ⟨j.succ, w⟩ ∧ N.orbit p = i j ∧
          N.cover p = 1 ∧ σ p = (G j).side w := by
    obtain ⟨j, z⟩ := p
    revert z
    refine Fin.cases (fun z hp => .inl ?_) (fun j z hp => .inr ?_) j
    · exact ⟨z, (hp0 0 z).1 hp, rfl, hN0 z, congrFun hNc ⟨0, z⟩, rfl⟩
    · exact ⟨j, z, (hp0 j.succ z).1 hp, rfl, hN1 j z, congrFun hNc ⟨j.succ, z⟩, rfl⟩
  -- the weight of an end
  have hpos (z : C.curve.Domain) (hz : z ∈ C.curve.punctures) : 0 < C.cover z :=
    (C.isEnd z hz).1
  -- the ends of the generators
  have hends (s : ℤˣ) (i' : ι) : (if s = 1 then R.upper k else R.lower k).1.1 (T i').orbit ≠ 0 ↔
      ∃ p ∈ p₀, σ p = s ∧ N.orbit p = i' := by
    rw [hE]
    constructor
    · intro h2
      by_cases h3 : C.rest (T i').orbit = 0
      · rw [h3, add_zero] at h2
        obtain ⟨z, hz, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
        obtain ⟨h4, h5, h6⟩ := Finset.mem_filter.1 hz
        exact ⟨⟨0, z⟩, (hp0 0 z).2 h4, h5, (hN0 z).trans (hinj h6)⟩
      · obtain ⟨j, rfl⟩ := (hr i').2 h3
        obtain ⟨w, hw, hs, -⟩ := hcyl j s
        exact ⟨⟨j.succ, w⟩, (hp0 j.succ w).2 hw, hs, hN1 j w⟩
    · rintro ⟨p, hp, rfl, rfl⟩
      obtain ⟨z, hz, -, h2, -, h3⟩ | ⟨j, w, -, -, h2, -⟩ := hcases p hp
      · have h4 : z ∈ E (σ p) (N.orbit p) := by simp [E, hz, h2, h3]
        have h4 := Finset.single_le_sum (f := C.cover) (fun _ _ => Nat.zero_le _) h4
        have h5 := hpos z hz
        omega
      · have h3 := (hr (i j)).1 ⟨j, rfl⟩
        rw [← h2] at h3
        exact fun h => h3 (Nat.add_eq_zero_iff.1 h).2
  -- at each side a hyperbolic orbit has at most one end
  have huniq (p : (graphsCurve G').Domain) (hp : p ∈ p₀) (h : (T (N.orbit p)).shear ≠ 0) :
      N.cover p = 1 ∧ ∀ p' ∈ p₀, σ p' = σ p → N.orbit p' = N.orbit p → p' = p := by
    have h1 : ∑ z ∈ E (σ p) (N.orbit p), C.cover z + C.rest (T (N.orbit p)).orbit ≤ 1 := by
      rw [← hE]
      exact (if σ p = 1 then R.upper k else R.lower k).1.2.1.2 _ ((hP.isHyperbolicOrbit_iff _).2 h)
    have h2 (z) (hz : z ∈ E (σ p) (N.orbit p)) : 1 ≤ C.cover z := hpos z (Finset.mem_filter.1 hz).1
    have h3 := Finset.sum_le_sum h2
    rw [← Finset.card_eq_sum_ones] at h3
    have h4 (z) (hz : z ∈ C.curve.punctures) (hσ : C.side z = σ p) (ho : C.orbit z = N.orbit p) :
        z ∈ E (σ p) (N.orbit p) := Finset.mem_filter.2 ⟨hz, hσ, ho ▸ rfl⟩
    have h5 (j) (ho : i j = N.orbit p) : C.rest (T (N.orbit p)).orbit ≠ 0 :=
      ho ▸ (hr (i j)).1 ⟨j, rfl⟩
    obtain ⟨z, hz, hpz, h6, h7, h8⟩ | ⟨j, w, hw, hpw, h6, h7, h8⟩ := hcases p hp
    · have h9 := h4 z hz h8.symm h6.symm
      have h10 := Finset.single_le_sum (f := C.cover) (fun _ _ => Nat.zero_le _) h9
      have h11 := h2 z h9
      refine ⟨by omega, fun p' hp' hσ ho => ?_⟩
      obtain ⟨z', hz', rfl, h6', -, h8'⟩ | ⟨j, w, -, -, h6', -⟩ := hcases p' hp'
      · have h12 := h4 z' hz' (h8'.symm.trans hσ) (h6'.symm.trans ho)
        rw [hpz, Finset.card_le_one.1 (by omega) z' h12 z h9]
      · exact absurd (h5 j (h6'.symm.trans ho)) (by omega)
    · refine ⟨h7, fun p' hp' hσ ho => ?_⟩
      have h9 := h5 j h6.symm
      obtain ⟨z', hz', rfl, h6', -, h8'⟩ | ⟨j', w', hw', rfl, h6', -, h8'⟩ := hcases p' hp'
      · have h10 := Finset.card_pos.2 ⟨z', h4 z' hz' (h8'.symm.trans hσ) (h6'.symm.trans ho)⟩
        omega
      · obtain rfl := hi (h6'.symm.trans (ho.trans h6))
        obtain ⟨w₀, -, -, h10⟩ := hcyl j' (σ p)
        rw [hpw, h10 w' hw' (h8'.symm.trans hσ), h10 w hw h8.symm]
  obtain ⟨l₀, r, h1, h2, h3, h4⟩ :=
    exists_list_precedes d.order (fun p => (T (N.orbit p)).orbit) p₀
  refine ⟨r, fun τ => l₀.filter fun p => σ p = τ ∧ (T (N.orbit p)).shear ≠ 0, h3, h4, huniq,
    fun τ => ⟨h2.filter _, fun p => by simp [h1]⟩, fun l hl τ => ?_⟩
  let q (i j : ι) : Prop := (T i).orbit ≠ (T j).orbit ∧ Precedes d.order (T i).orbit (T j).orbit
  have h5 : Std.Irrefl q := ⟨fun i h => h.1 rfl⟩
  have h6 : Std.Antisymm q := ⟨fun i j h h' => hinj (d.order.le_antisymm _ _ h.2 h'.2)⟩
  refine List.Pairwise.eq_of_mem_iff (r := q) (List.pairwise_map.2 ?_) (hl τ).1 fun i' => ?_
  · refine (h2.filter _).imp_of_mem fun {a b} ha hb hab => ?_
    simp only [List.mem_filter, h1, decide_eq_true_eq] at ha hb
    refine ⟨fun h => hab.ne ?_, h4 a ha.1 b hb.1 hab.le⟩
    rw [(huniq b hb.1 hb.2.2).2 a ha.1 (ha.2.1.trans hb.2.1.symm) (hinj h)]
  · rw [(hl τ).2, hends]
    simp only [List.mem_map, List.mem_filter, h1, decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨hp, hσ, hs⟩, rfl⟩
      exact ⟨hs, p, hp, hσ, rfl⟩
    · rintro ⟨hs, p, hp, hσ, rfl⟩
      exact ⟨p, ⟨hp, hσ, hs⟩, rfl⟩

end SeibergWitten.VortexSurface

/-
Cutting the class of a disc along the annuli of a rooted tree.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.DiscClass
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Parent

/-!
# Cutting a disc along nested annuli

For each vertex `c` other than the root of a rooted tree let `K c ⊆ N c` be a closed and an open
subset of the plane, nested as the branches of the tree are, and let a map `w` of the disc be the
constant `q c` on `N c \ K c`.  Then the relative class of `w` is the sum over the vertices of the
classes of the pieces: on each the smaller sets of the children are capped by their constants and
the outside of its own set by its constant.  A piece whose circle goes to a point outside `L`
still has a class, that of the chain less the constant one.

## Main definitions

* `Symplectic.GromovCompactness.cappedClass L p v`: the class of `v` less the constant `p`.
* `Symplectic.GromovCompactness.treePiece`: the piece at a vertex.

## Main results

* `cappedClass_eq_discClass`, `cappedClass_eq_sphereClass`: the two cases of a capped class.
* `discClass_eq_sum_cappedClass`: the class is the sum over the pieces.
-/

open Set Metric Filter Topology AlgebraicTopology SingularSubdivision JHolomorphic

noncomputable section

universe u

namespace Symplectic.GromovCompactness

variable {M : Type u} [TopologicalSpace M] {L : Set M} {p q : M} {v w v₀ b : ℂ → M}

open Classical in
/-- The class relative to `L` of a map of the disc less that of the constant `p`. -/
def cappedClass (L : Set M) (p : M) (v : ℂ → M) :
    relativeHomology ℤ (univ : Set M) L (subset_univ L) 2 :=
  if h : ContinuousOn v (closedBall 0 1) then
    relativeClass L (Finsupp.single (toSimplex v h) 1 -
      Finsupp.single (ContinuousMap.const (Splx 2) p) 1)
  else 0

/-- The chain of a capped map has its boundary in `L`. -/
theorem range_subset_of_capped (hv : ContinuousOn v (closedBall 0 1))
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, v z ∈ L ∧ p ∈ L ∨ v z = p) :
    ∀ τ ∈ (sbdry M 1 (Finsupp.single (toSimplex v hv) 1 -
      Finsupp.single (ContinuousMap.const (Splx 2) p) 1)).support, range τ ⊆ L := by
  by_cases hp : p ∈ L
  · rw [map_sub]
    exact range_subset_of_mem_support_sub
      (range_subset_of_boundary fun t ht =>
        (hb _ (mem_sphere_zero_iff_norm.2 ht)).elim And.left fun h => mem_of_eq_of_mem h hp)
      (range_subset_of_boundary fun _ _ => hp)
  · rw [sbdry_single_sub_const fun t ht =>
      (hb _ (mem_sphere_zero_iff_norm.2 ht)).resolve_left fun h => hp h.2]
    simp

/-- The capped class depends on the values on the disc only. -/
theorem cappedClass_congr (hv : ContinuousOn v (closedBall 0 1))
    (h : EqOn w v (closedBall 0 1)) : cappedClass L p w = cappedClass L p v := by
  rw [cappedClass, cappedClass, dif_pos hv, dif_pos (hv.congr h)]
  congr 3
  exact ContinuousMap.ext fun t => h (discSimplex_mem_closedBall t)

/-- Capped at a point of `L`, a disc with boundary in `L` keeps its class. -/
theorem cappedClass_eq_discClass (hp : p ∈ L) (hv : ContinuousOn v (closedBall 0 1))
    (hb : MapsTo v (sphere 0 1) L) : cappedClass L p v = discClass L v := by
  have hc : ContinuousOn (fun _ : ℂ => p) (closedBall 0 1) := continuousOn_const
  have hcb : MapsTo (fun _ : ℂ => p) (sphere (0 : ℂ) 1) L := fun _ _ => hp
  rw [cappedClass, dif_pos hv, relativeClass_sub _ _
    (range_subset_of_boundary (mapsTo_toSimplex hv hb))
    (range_subset_of_boundary fun _ _ => hp), ← discClass_eq_relativeClass hv hb]
  have : discClass L (fun _ => p) =
      relativeClass L (Finsupp.single (ContinuousMap.const (Splx 2) p) 1) :=
    discClass_eq_relativeClass hc hcb
  rw [← this, discClass_eq_zero hc fun _ _ => hp, sub_zero]

/-- The capped class of a sphere that is `p` outside the open disc is the image of its class. -/
theorem cappedClass_eq_sphereClass {S : OnePoint ℂ → M} (hS : Continuous S)
    (hout : ∀ z : ℂ, 1 ≤ ‖z‖ → S z = p) (hinf : S OnePoint.infty = p) :
    cappedClass L p (fun z : ℂ => S z) =
      (relativeHomology.map ℤ (ContinuousMap.id M) (subset_univ ∅) (subset_univ L)
        (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass S) := by
  have hc : ContinuousOn (fun z : ℂ => S z) (closedBall 0 1) :=
    (hS.comp OnePoint.continuous_coe).continuousOn
  rw [cappedClass, dif_pos hc, map_sphereClass_eq hS hout hinf hc]

/-- Two continuous maps which agree with a map on two open sets covering a set. -/
theorem continuousOn_of_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {D : Set X}
    {f g₀ g₁ : X → Y} {U₀ U₁ : Set X} (h₀ : IsOpen U₀) (h₁ : IsOpen U₁) (hc : D ⊆ U₀ ∪ U₁)
    (hg₀ : ContinuousOn g₀ (D ∩ U₀)) (hg₁ : ContinuousOn g₁ (D ∩ U₁))
    (e₀ : EqOn f g₀ (D ∩ U₀)) (e₁ : EqOn f g₁ (D ∩ U₁)) : ContinuousOn f D := fun x hx =>
  (hc hx).elim
    (fun h => (continuousWithinAt_inter (h₀.mem_nhds h)).1 ((hg₀.congr e₀) x ⟨hx, h⟩))
    fun h => (continuousWithinAt_inter (h₁.mem_nhds h)).1 ((hg₁.congr e₁) x ⟨hx, h⟩)

/-- **Cutting once.**  Where `v` is `q` between `K` and `N`, its capped class is that of the map
with `K` replaced by `q` and that of the map with the outside of `N` replaced by `q`. -/
theorem cappedClass_eq_add {K N : Set ℂ} (hK : IsClosed K) (hN : IsOpen N) (hKN : K ⊆ N)
    (hv : ContinuousOn v (closedBall 0 1))
    (hvb : ∀ z ∈ sphere (0 : ℂ) 1, v z ∈ L ∧ p ∈ L ∨ v z = p)
    (hneck : ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ N → z ∉ K → v z = q)
    (hq : ∀ z ∈ sphere (0 : ℂ) 1, z ∈ N → q ∈ L ∧ p ∈ L)
    [DecidablePred (· ∈ K)] [DecidablePred (· ∈ N)] :
    cappedClass L p v =
      cappedClass L p (K.piecewise (fun _ => q) v) +
        cappedClass L q (N.piecewise v fun _ => q) := by
  set v₀ := K.piecewise (fun _ => q) v
  set b := N.piecewise v fun _ => q
  have hcover : closedBall (0 : ℂ) 1 ⊆ Kᶜ ∪ N := fun z _ =>
    (Classical.em (z ∈ K)).elim (fun h => Or.inr (hKN h)) Or.inl
  have e₀ : ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ Kᶜ → v₀ z = v z ∧ b z = q := fun z hz h => by
    refine ⟨piecewise_eq_of_notMem _ _ _ h, ?_⟩
    by_cases hzN : z ∈ N
    · exact (piecewise_eq_of_mem _ _ _ hzN).trans (hneck z hz hzN h)
    · exact piecewise_eq_of_notMem _ _ _ hzN
  have e₁ : ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ N → b z = v z ∧ v₀ z = q := fun z hz h => by
    refine ⟨piecewise_eq_of_mem _ _ _ h, ?_⟩
    by_cases hzK : z ∈ K
    · exact piecewise_eq_of_mem _ _ _ hzK
    · exact (piecewise_eq_of_notMem _ _ _ hzK).trans (hneck z hz h hzK)
  have hv₀ : ContinuousOn v₀ (closedBall 0 1) :=
    continuousOn_of_cover hK.isOpen_compl hN hcover (hv.mono inter_subset_left)
      (continuousOn_const (c := q)) (fun z hz => (e₀ z hz.1 hz.2).1) fun z hz => (e₁ z hz.1 hz.2).2
  have hb : ContinuousOn b (closedBall 0 1) :=
    continuousOn_of_cover hK.isOpen_compl hN hcover (continuousOn_const (c := q))
      (hv.mono inter_subset_left) (fun z hz => (e₀ z hz.1 hz.2).2) fun z hz => (e₁ z hz.1 hz.2).1
  have hv₀b : ∀ z ∈ sphere (0 : ℂ) 1, v₀ z ∈ L ∧ p ∈ L ∨ v₀ z = p := fun z hz => by
    by_cases hzN : z ∈ N
    · rw [(e₁ z (sphere_subset_closedBall hz) hzN).2]
      exact Or.inl (hq z hz hzN)
    · rw [show v₀ z = v z from piecewise_eq_of_notMem _ _ _ fun h => hzN (hKN h)]
      exact hvb z hz
  have hbb : ∀ z ∈ sphere (0 : ℂ) 1, b z ∈ L ∧ q ∈ L ∨ b z = q := fun z hz => by
    by_cases hzN : z ∈ N
    · obtain ⟨hqL, hpL⟩ := hq z hz hzN
      rw [(e₁ z (sphere_subset_closedBall hz) hzN).1]
      exact (hvb z hz).elim (fun h => Or.inl ⟨h.1, hqL⟩) fun h => Or.inl ⟨h.symm ▸ hpL, hqL⟩
    · exact Or.inr (piecewise_eq_of_notMem _ _ _ hzN)
  let Q : C(Splx 2, M) := ContinuousMap.const _ q
  have hbd : (EqOn (toSimplex v hv) (toSimplex v₀ hv₀) triangleBoundary ∧
      EqOn Q (toSimplex b hb) triangleBoundary) ∨
      (MapsTo (toSimplex v hv) triangleBoundary L ∧ MapsTo Q triangleBoundary L ∧
        MapsTo (toSimplex v₀ hv₀) triangleBoundary L ∧
          MapsTo (toSimplex b hb) triangleBoundary L) := by
    by_cases hpq : q ∈ L ∧ p ∈ L
    · have key : ∀ {f : ℂ → M} {r : M} (hf : ContinuousOn f (closedBall 0 1)), r ∈ L →
          (∀ z ∈ sphere (0 : ℂ) 1, f z ∈ L ∧ r ∈ L ∨ f z = r) →
          MapsTo (toSimplex f hf) triangleBoundary L := fun hf hr h t ht =>
        (h _ (mem_sphere_zero_iff_norm.2 ht)).elim And.left fun he => mem_of_eq_of_mem he hr
      exact Or.inr ⟨key hv hpq.2 hvb, fun _ _ => hpq.1, key hv₀ hpq.2 hv₀b, key hb hpq.1 hbb⟩
    · have h : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ N := fun z hz h => hpq (hq z hz h)
      exact Or.inl ⟨fun t ht => (piecewise_eq_of_notMem K (fun _ => q) v fun h' =>
          h _ (mem_sphere_zero_iff_norm.2 ht) (hKN h')).symm,
        fun t ht =>
          (piecewise_eq_of_notMem N v (fun _ => q) (h _ (mem_sphere_zero_iff_norm.2 ht))).symm⟩
  obtain ⟨c, e, hce, he⟩ := exists_triangle_cover (L := L) hK.isOpen_compl hN hcover
    (f₀ := toSimplex v hv) (f₁ := Q) (g₀ := toSimplex v₀ hv₀) (g₁ := toSimplex b hb)
    ⟨fun t ht => (e₀ _ (discSimplex_mem_closedBall t) ht).1.symm,
      fun t ht => (e₀ _ (discSimplex_mem_closedBall t) ht).2.symm⟩
    ⟨fun t ht => (e₁ _ (discSimplex_mem_closedBall t) ht).1.symm,
      fun t ht => (e₁ _ (discSimplex_mem_closedBall t) ht).2.symm⟩ hbd
  have b₀ := range_subset_of_capped hv₀ hv₀b
  have b₁ := range_subset_of_capped hb hbb
  rw [cappedClass, cappedClass, cappedClass, dif_pos hv, dif_pos hv₀, dif_pos hb,
    ← relativeClass_add _ _ b₀ b₁]
  exact relativeClass_eq_of_sub (range_subset_of_capped hv hvb)
    (by rw [map_add]; exact range_subset_of_mem_support_add b₀ b₁)
    (b := c) (e := e) (by rw [← hce]; abel) he

section Finite

variable {ι : Type*} {K N : ι → Set ℂ} {r : ι → M}

open Classical in
/-- The map with each of the sets `K i` replaced by its constant. -/
def capOff (K : ι → Set ℂ) (r : ι → M) (s : Finset ι) (v : ℂ → M) (z : ℂ) : M :=
  if h : ∃ i ∈ s, z ∈ K i then r h.choose else v z

omit [TopologicalSpace M] in
/-- Outside all the sets the map is unchanged. -/
theorem capOff_of_notMem {s : Finset ι} {z : ℂ} (h : ∀ i ∈ s, z ∉ K i) :
    capOff K r s v z = v z :=
  dif_neg fun ⟨i, hi, hz⟩ => h i hi hz

omit [TopologicalSpace M] in
/-- On one of disjoint sets the value is its constant. -/
theorem capOff_of_mem {s : Finset ι} (hd : (s : Set ι).PairwiseDisjoint K) {i : ι} (hi : i ∈ s)
    {z : ℂ} (hz : z ∈ K i) : capOff K r s v z = r i := by
  have h : ∃ i ∈ s, z ∈ K i := ⟨i, hi, hz⟩
  rw [capOff, dif_pos h, hd.elim_set h.choose_spec.1 hi z h.choose_spec.2 hz]

variable (hK : ∀ i, IsClosed (K i)) (hN : ∀ i, IsOpen (N i))

open Classical in
include hK hN in
/-- **Cutting at disjoint places**: continuity, boundary values and classes. -/
theorem capOff_spec (s : Finset ι) (hKN : ∀ i ∈ s, K i ⊆ N i)
    (hd : (s : Set ι).PairwiseDisjoint N) (hv : ContinuousOn v (closedBall 0 1))
    (hvb : ∀ z ∈ sphere (0 : ℂ) 1, v z ∈ L ∧ p ∈ L ∨ v z = p)
    (hneck : ∀ i ∈ s, ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ N i → z ∉ K i → v z = r i)
    (hr : ∀ i ∈ s, ∀ z ∈ sphere (0 : ℂ) 1, z ∈ N i → r i ∈ L ∧ p ∈ L) :
    ContinuousOn (capOff K r s v) (closedBall 0 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, capOff K r s v z ∈ L ∧ p ∈ L ∨ capOff K r s v z = p) ∧
      cappedClass L p v = cappedClass L p (capOff K r s v) +
        ∑ i ∈ s, cappedClass L (r i) ((N i).piecewise v fun _ => r i) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : capOff K r ∅ v = v := funext fun z => capOff_of_notMem (by simp)
    rw [h]
    exact ⟨hv, hvb, by simp⟩
  | @insert i s hi ih =>
    have hdK : ((insert i s : Finset ι) : Set ι).PairwiseDisjoint K := fun a ha b hb hab =>
      (hd ha hb hab).mono (hKN a ha) (hKN b hb)
    obtain ⟨hc, hcb, hsum⟩ := ih (fun j hj => hKN j (Finset.mem_insert_of_mem hj))
      (hd.subset (Finset.coe_subset.2 (Finset.subset_insert _ _)))
      (fun j hj => hneck j (Finset.mem_insert_of_mem hj))
      (fun j hj => hr j (Finset.mem_insert_of_mem hj))
    have his := Finset.mem_insert_self i s
    have hdisj : ∀ j ∈ s, ∀ z, z ∈ N i → z ∉ K j := fun j hj z hzi hzj =>
      Set.disjoint_left.1 (hd his (Finset.mem_insert_of_mem hj) fun e => hi (e ▸ hj)) hzi
        (hKN j (Finset.mem_insert_of_mem hj) hzj)
    have hon : ∀ z, z ∈ N i → capOff K r s v z = v z := fun z hz =>
      capOff_of_notMem fun j hj => hdisj j hj z hz
    have heq : (K i).piecewise (fun _ => r i) (capOff K r s v) = capOff K r (insert i s) v := by
      funext z
      by_cases hz : z ∈ K i
      · rw [piecewise_eq_of_mem _ _ _ hz, capOff_of_mem hdK his hz]
      · rw [piecewise_eq_of_notMem _ _ _ hz]
        by_cases h : ∃ j ∈ s, z ∈ K j
        · obtain ⟨j, hj, hzj⟩ := h
          rw [capOff_of_mem (hdK.subset (Finset.coe_subset.2 (Finset.subset_insert _ _))) hj hzj,
            capOff_of_mem hdK (Finset.mem_insert_of_mem hj) hzj]
        · rw [capOff_of_notMem fun j hj h' => h ⟨j, hj, h'⟩, capOff_of_notMem]
          simp only [Finset.mem_insert]
          rintro j (rfl | hj)
          exacts [hz, fun h' => h ⟨j, hj, h'⟩]
    have hcap := cappedClass_eq_add (L := L) (p := p) (q := r i) (hK i) (hN i) (hKN i his) hc hcb
      (fun z hz hzN hzK => (hon z hzN).trans (hneck i his z hz hzN hzK)) (hr i his)
    have hc' : ContinuousOn (capOff K r (insert i s) v) (closedBall 0 1) := heq ▸
      continuousOn_of_cover (hK i).isOpen_compl (hN i)
        (fun z _ => (Classical.em (z ∈ K i)).elim (fun h => Or.inr (hKN i his h)) Or.inl)
        (hc.mono inter_subset_left) (continuousOn_const (c := r i))
        (fun z hz => piecewise_eq_of_notMem _ _ _ hz.2) fun z hz => by
          by_cases h : z ∈ K i
          · exact piecewise_eq_of_mem _ _ _ h
          · rw [piecewise_eq_of_notMem _ _ _ h, hon z hz.2, hneck i his z hz.1 hz.2 h]
    refine ⟨hc', fun z hz => ?_, ?_⟩
    · rw [← heq]
      by_cases h : z ∈ K i
      · rw [piecewise_eq_of_mem _ _ _ h]
        exact Or.inl (hr i his z hz (hKN i his h))
      · rw [piecewise_eq_of_notMem _ _ _ h]
        exact hcb z hz
    · have hbranch : (N i).piecewise (capOff K r s v) (fun _ => r i) =
          (N i).piecewise v fun _ => r i := by
        funext z
        by_cases hz : z ∈ N i <;> simp [hz, hon z]
      rw [hsum, hcap, heq, hbranch, Finset.sum_insert hi, add_assoc]

end Finite

section Tree

variable {V : Type*} [Fintype V] {parent : V → V} {root : V} {rank : V → ℕ} {K N : V → Set ℂ}
  {r : V → M}

open Classical in
/-- The children of a vertex as a finite set. -/
def childFinset (parent : V → V) (root x : V) : Finset V :=
  Finset.univ.filter fun c => c ≠ root ∧ parent c = x

/-- Membership in the children. -/
theorem mem_childFinset {x c : V} : c ∈ childFinset parent root x ↔ c ≠ root ∧ parent c = x := by
  simp [childFinset]

open Classical in
/-- The piece at the vertex `x`: its children's sets and the outside of its own set are capped. -/
def treePiece (parent : V → V) (root : V) (K N : V → Set ℂ) (r : V → M) (w : ℂ → M) (x : V) :
    ℂ → M :=
  capOff K r (childFinset parent root x)
    (if x = root then w else (N x).piecewise w fun _ => r x)

open Classical in
/-- **The class is the sum over the pieces.** -/
theorem discClass_eq_sum_cappedClass (h : IsRootedBy parent root rank)
    (hK : ∀ c, IsClosed (K c)) (hN : ∀ c, IsOpen (N c)) (hKN : ∀ c, c ≠ root → K c ⊆ N c)
    (hsib : ∀ a c, a ≠ root → c ≠ root → a ≠ c → parent a = parent c → Disjoint (N a) (N c))
    (hnest : ∀ c, c ≠ root → parent c ≠ root → N c ⊆ K (parent c))
    (hw : ContinuousOn w (closedBall 0 1)) (hwb : MapsTo w (sphere 0 1) L) (hroot : r root ∈ L)
    (hneck : ∀ c, c ≠ root → ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ N c → z ∉ K c → w z = r c)
    (hr : ∀ c, c ≠ root → ∀ z ∈ sphere (0 : ℂ) 1, z ∈ N c → r c ∈ L) :
    discClass L w = ∑ x, cappedClass L (r x) (treePiece parent root K N r w x) ∧
      ∀ x, ContinuousOn (treePiece parent root K N r w x) (closedBall 0 1) ∧
        ∀ z ∈ sphere (0 : ℂ) 1, treePiece parent root K N r w x z ∈ L ∧ r x ∈ L ∨
          treePiece parent root K N r w x z = r x := by
  set branch : V → ℂ → M := fun x => if x = root then w else (N x).piecewise w fun _ => r x
  have hbc : ∀ x, ContinuousOn (branch x) (closedBall 0 1) := fun x => by
    rcases eq_or_ne x root with rfl | hx
    · simpa only [branch, if_pos rfl] using hw
    · simp only [branch, if_neg hx]
      refine continuousOn_of_cover (hK x).isOpen_compl (hN x)
        (fun z _ => (Classical.em (z ∈ K x)).elim (fun h => Or.inr (hKN x hx h)) Or.inl)
        (continuousOn_const (c := r x)) (hw.mono inter_subset_left) (fun z hz => ?_)
        fun z hz => piecewise_eq_of_mem _ _ _ hz.2
      by_cases hzN : z ∈ N x
      · exact (piecewise_eq_of_mem _ _ _ hzN).trans (hneck x hx z hz.1 hzN hz.2)
      · exact piecewise_eq_of_notMem _ _ _ hzN
  have hbb : ∀ x, ∀ z ∈ sphere (0 : ℂ) 1, branch x z ∈ L ∧ r x ∈ L ∨ branch x z = r x := by
    intro x z hz
    rcases eq_or_ne x root with rfl | hx
    · simp only [branch, if_pos rfl]
      exact Or.inl ⟨hwb hz, hroot⟩
    · simp only [branch, if_neg hx]
      by_cases hzN : z ∈ N x
      · exact Or.inl ⟨(piecewise_eq_of_mem _ _ _ hzN).symm ▸ hwb hz, hr x hx z hz hzN⟩
      · exact Or.inr (piecewise_eq_of_notMem _ _ _ hzN)
  have hbN : ∀ x, ∀ c ∈ childFinset parent root x, ∀ z ∈ N c, branch x z = w z := by
    intro x c hc z hz
    obtain ⟨hcr, rfl⟩ := mem_childFinset.1 hc
    rcases eq_or_ne (parent c) root with he | hne
    · simp only [branch, if_pos he]
    · simp only [branch, if_neg hne]
      exact piecewise_eq_of_mem _ _ _ (hKN _ hne (hnest c hcr hne hz))
  have hspec : ∀ x, _ := fun x => capOff_spec (L := L) (p := r x) (r := r) hK hN
    (childFinset parent root x) (fun c hc => hKN c (mem_childFinset.1 hc).1)
    (fun a ha c hc hac => hsib a c (mem_childFinset.1 ha).1 (mem_childFinset.1 hc).1 hac
      ((mem_childFinset.1 ha).2.trans (mem_childFinset.1 hc).2.symm))
    (hbc x) (hbb x)
    (fun c hc z hz hzN hzK => (hbN x c hc z hzN).trans
      (hneck c (mem_childFinset.1 hc).1 z hz hzN hzK))
    fun c hc z hz hzN => ⟨hr c (mem_childFinset.1 hc).1 z hz hzN, by
      obtain ⟨hcr, rfl⟩ := mem_childFinset.1 hc
      rcases eq_or_ne (parent c) root with he | hne
      · exact he ▸ hroot
      · exact hr _ hne z hz (hKN _ hne (hnest c hcr hne hzN))⟩
  refine ⟨?_, fun x => ⟨(hspec x).1, (hspec x).2.1⟩⟩
  have hrec : ∀ x, cappedClass L (r x) (branch x) =
      cappedClass L (r x) (treePiece parent root K N r w x) +
        ∑ c with c ≠ root ∧ parent c = x, cappedClass L (r c) (branch c) := by
    intro x
    rw [(hspec x).2.2]
    refine congrArg _ (Finset.sum_congr rfl fun c hc => ?_)
    have hc' := mem_childFinset.1 (show c ∈ childFinset parent root x from hc)
    rw [show branch c = (N c).piecewise w fun _ => r c from if_neg hc'.1]
    refine congrArg _ (funext fun z => ?_)
    by_cases hz : z ∈ N c <;> simp [hz, hbN x c hc z]
  have hsum := h.eq_sum_below _ _ hrec root
  rw [Finset.filter_true_of_mem fun x _ => h.isBelow_root x] at hsum
  rw [← hsum]
  simp only [branch, if_pos rfl]
  exact (cappedClass_eq_discClass hroot hw hwb).symm

end Tree

end Symplectic.GromovCompactness

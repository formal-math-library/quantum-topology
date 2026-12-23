/-
The turning numbers of the induced multicurve of a 2–3 move.
-/
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Induced
import Canon.Lemmas.ThreeDIndex.NormalVector

/-!
# The turning numbers under a 2–3 move

Each of the three pairs of opposite edges of a tetrahedron of the bipyramid is given by the names of
its four ends.  In these coordinates the turning numbers of `γ` and of the induced multicurve
satisfy the six relations of the pentagon identity: they are linear in the signed numbers of arcs,
and the only relations used are those of the crossings of the old diagonals.
-/

noncomputable section

open Finset Equiv ThreeDIndex.Moves

namespace TuraevViro.GluedTetrahedra

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- The ends of the pairs of opposite edges of `T₀` and `T₄`, in that order, for the coordinates of
the pentagon identity. -/
def oldNames : Fin 2 → Fin 3 → Fin 4 → Fin 5 :=
  ![![![1, 4, 2, 3], ![1, 2, 3, 4], ![1, 3, 2, 4]],
    ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 1, 2]]]

/-- The ends of the pairs of opposite edges of `T₁`, `T₂`, `T₃`. -/
def newNames : Fin 3 → Fin 3 → Fin 4 → Fin 5 :=
  ![![![0, 3, 2, 4], ![0, 4, 2, 3], ![0, 2, 3, 4]],
    ![![0, 1, 3, 4], ![0, 4, 1, 3], ![0, 3, 1, 4]],
    ![![0, 2, 1, 4], ![0, 4, 1, 2], ![0, 1, 2, 4]]]

theorem oldNames_ne : ∀ i c a, oldNames i c a ≠ missedOld i.rev := by decide +kernel

theorem newNames_ne : ∀ k c a, newNames k c a ≠ missedNew k := by decide +kernel

theorem oldNames_injective : ∀ i c, Function.Injective (oldNames i c) := by
  unfold Function.Injective
  decide +kernel

theorem newNames_injective : ∀ k c, Function.Injective (newNames k c) := by
  unfold Function.Injective
  decide +kernel

/-- The sum over the four ordered pairs of a pair of opposite edges. -/
def oppositeSum (g : Fin 5 → Fin 5 → ℤ) (n : Fin 4 → Fin 5) : ℤ :=
  g (n 0) (n 1) + g (n 1) (n 0) + g (n 2) (n 3) + g (n 3) (n 2)

open Classical in
/-- The signed numbers of induced arcs, from the numbers `S` of old arcs and `τ` of arcs through
both old triangles. -/
def newCount (S : Fin 2 → Fin 5 → Fin 5 → ℤ) (τ : Fin 5 → Fin 5 → ℤ) (k : Fin 3)
    (v w : Fin 5) : ℤ :=
  if IsPole v then (if IsPole w then 0 else S (poleTet v) v w)
  else if IsPole w then
    S (poleTet w) v w - (S (poleTet w) v (thirdEquator (missedNew k) v) -
      τ v (thirdEquator (missedNew k) v))
  else τ v w

/-- The signed numbers of arcs satisfy the six relations of the bipyramid. -/
theorem bipyramidRelation_count (S : Fin 2 → Fin 5 → Fin 5 → ℤ) (τ : Fin 5 → Fin 5 → ℤ)
    (hd : ∀ v x y : Fin 5, ¬IsPole v → ¬IsPole x → ¬IsPole y → v ≠ x → v ≠ y → x ≠ y →
      S 0 v x - S 0 v y = S 1 v x - S 1 v y)
    (hτ : ∀ v x y : Fin 5, ¬IsPole v → ¬IsPole x → ¬IsPole y → v ≠ x → v ≠ y → x ≠ y →
      τ v x + τ v y = S 0 v x + S 1 v y) :
    BipyramidRelation (fun i c => oppositeSum (S i.rev) (oldNames i c))
      (fun k c => oppositeSum (newCount S τ k) (newNames k c)) := by
  obtain ⟨t12, t13, t21, t23, t31, t32⟩ : thirdEquator 1 2 = 3 ∧ thirdEquator 1 3 = 2 ∧
      thirdEquator 2 1 = 3 ∧ thirdEquator 2 3 = 1 ∧ thirdEquator 3 1 = 2 ∧
      thirdEquator 3 2 = 1 := by decide
  have h1 := hd 1 2 3 (by simp [IsPole]) (by simp [IsPole]) (by simp [IsPole]) (by decide)
    (by decide) (by decide)
  have h2 := hd 2 1 3 (by simp [IsPole]) (by simp [IsPole]) (by simp [IsPole]) (by decide)
    (by decide) (by decide)
  have h3 := hd 3 1 2 (by simp [IsPole]) (by simp [IsPole]) (by simp [IsPole]) (by decide)
    (by decide) (by decide)
  have h4 := hτ 1 2 3 (by simp [IsPole]) (by simp [IsPole]) (by simp [IsPole]) (by decide)
    (by decide) (by decide)
  have h5 := hτ 2 1 3 (by simp [IsPole]) (by simp [IsPole]) (by simp [IsPole]) (by decide)
    (by decide) (by decide)
  have h6 := hτ 3 1 2 (by simp [IsPole]) (by simp [IsPole]) (by simp [IsPole]) (by decide)
    (by decide) (by decide)
  constructor <;>
    simp [oppositeSum, oldNames, newNames, newCount, poleTet, missedNew, IsPole, t12, t13, t21,
      t23, t31, t32] <;>
    linarith

/-- The indicators of the classes of the nine edges satisfy the six relations. -/
theorem bipyramidRelation_edge (g : Fin 5 → Fin 5 → ℤ) (h : g 0 4 = 0) :
    BipyramidRelation (fun i c => g (oldNames i c 0) (oldNames i c 1) +
        g (oldNames i c 2) (oldNames i c 3))
      (fun k c => g (newNames k c 0) (newNames k c 1) + g (newNames k c 2) (newNames k c 3)) := by
  constructor <;> simp [oldNames, newNames, h] <;> ring

/-- The turning number of a pair of opposite edges is the sum over its four ordered pairs. -/
theorem NormalMulticurve.turningNumber_pairIndex {T : GluedTetrahedra M} (γ : T.NormalMulticurve)
    (t : T.Tet) {n : Fin 4 → Fin 4} (hn : Function.Injective n) :
    γ.turningNumber t (pairIndex (n 0) (n 1)) =
      γ.cornerTurning t (n 0) (n 1) + γ.cornerTurning t (n 1) (n 0) +
        γ.cornerTurning t (n 2) (n 3) + γ.cornerTurning t (n 3) (n 2) := by
  classical
  have key : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({π : Perm (Fin 4) | Perm.sign π = 1 ∧ pairIndex (π 0) (π 1) = pairIndex a b} :
        Finset (Perm (Fin 4))).image (fun π => (π 0, π 1)) = {(a, b), (b, a), (c, d), (d, c)} := by
    decide +kernel
  have hset : ({π : Perm (Fin 4) | Perm.sign π = 1 ∧
      (leadingEdge π).parameterIndex = pairIndex (n 0) (n 1)} : Finset (Perm (Fin 4))) =
      ({π : Perm (Fin 4) | Perm.sign π = 1 ∧ pairIndex (π 0) (π 1) = pairIndex (n 0) (n 1)} :
        Finset (Perm (Fin 4))) :=
    filter_congr fun π _ => by rw [parameterIndex_eq_pairIndex (s := leadingEdge π) rfl]
  have hinj : Set.InjOn (fun π : Perm (Fin 4) => (π 0, π 1))
      ↑({π : Perm (Fin 4) | Perm.sign π = 1 ∧ pairIndex (π 0) (π 1) = pairIndex (n 0) (n 1)} :
        Finset (Perm (Fin 4))) := fun π hπ σ hσ h =>
    eq_of_sign_eq_one π σ (mem_filter.1 hπ).2.1 (mem_filter.1 hσ).2.1 (congrArg Prod.fst h)
      (congrArg Prod.snd h)
  rw [turningNumber, hset, ← Finset.sum_image (f := fun p => γ.cornerTurning t p.1 p.2) hinj,
    key _ _ (n 2) (n 3) (hn.ne (by decide)) (hn.ne (by decide)) (hn.ne (by decide))
      (hn.ne (by decide)) (hn.ne (by decide)) (hn.ne (by decide))]
  simp [hn.eq_iff, add_assoc]

/-- Three edges at one vertex with different other ends have the three parameters. -/
theorem bijective_pairIndex_names {p : Fin 5} {f : Fin 5 → Fin 4}
    (hf : Set.InjOn f {p}ᶜ) {N : Fin 3 → Fin 4 → Fin 5} (hp : ∀ c a, N c a ≠ p)
    (hi : ∀ c, Function.Injective (N c))
    (hs : ∀ c c', c ≠ c' → N c 0 = N c' 0 ∧ N c 1 ≠ N c' 1) :
    Function.Bijective fun c => pairIndex (f (N c 0)) (f (N c 1)) := by
  have key : ∀ a x y : Fin 4, x ≠ y → x ≠ a → y ≠ a → pairIndex a x ≠ pairIndex a y := by
    decide +kernel
  refine Finite.injective_iff_bijective.1 fun c c' h => by_contra fun hne => ?_
  obtain ⟨h0, h1⟩ := hs c c' hne
  simp only [h0] at h
  exact key _ _ _ (hf.ne (hp c 1) (hp c' 1) h1)
    (hf.ne (hp c 1) (hp c' 0) fun e => absurd (hi c (e.trans h0.symm)) (by decide))
    (hf.ne (hp c' 1) (hp c' 0) ((hi c').ne (by decide))) h

namespace TwoThreeMove

variable {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')

theorem oldVertex_injOn (j : Fin 2) : Set.InjOn (m.oldVertex j) {missedOld j}ᶜ :=
  fun v hv w hw h => by rw [← m.oldLabel_oldVertex hv, h, m.oldLabel_oldVertex hw]

theorem newVertex_injOn (k : Fin 3) : Set.InjOn (m.newVertex k) {missedNew k}ᶜ :=
  fun v hv w hw h => by rw [← m.newLabel_newVertex hv, h, m.newLabel_newVertex hw]

/-- The parameters of `T₀` and `T₄` in the coordinates of the pentagon identity. -/
def oldCoord (i : Fin 2) : Perm (Fin 3) :=
  Equiv.ofBijective _ <| bijective_pairIndex_names (m.oldVertex_injOn i.rev) (oldNames_ne i)
    (oldNames_injective i) <| by revert i; decide +kernel

/-- The parameters of `T₁`, `T₂`, `T₃` in the coordinates of the pentagon identity. -/
def newCoord (k : Fin 3) : Perm (Fin 3) :=
  Equiv.ofBijective _ <| bijective_pairIndex_names (m.newVertex_injOn k) (newNames_ne k)
    (newNames_injective k) <| by revert k; decide +kernel

theorem oldCoord_apply (i : Fin 2) (c : Fin 3) : m.oldCoord i c =
    pairIndex (m.oldVertex i.rev (oldNames i c 0)) (m.oldVertex i.rev (oldNames i c 1)) := rfl

theorem newCoord_apply (k : Fin 3) (c : Fin 3) : m.newCoord k c =
    pairIndex (m.newVertex k (newNames k c 0)) (m.newVertex k (newNames k c 1)) := rfl

theorem injective_oldVertex_names (i : Fin 2) (c : Fin 3) :
    Function.Injective fun a => m.oldVertex i.rev (oldNames i c a) :=
  fun a b h => oldNames_injective i c
    (m.oldVertex_injOn i.rev (oldNames_ne i c a) (oldNames_ne i c b) h)

theorem injective_newVertex_names (k : Fin 3) (c : Fin 3) :
    Function.Injective fun a => m.newVertex k (newNames k c a) :=
  fun a b h => newNames_injective k c
    (m.newVertex_injOn k (newNames_ne k c a) (newNames_ne k c b) h)

end TwoThreeMove

namespace TwoThreeMove

variable {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')
  (γ : T.NormalMulticurve)

theorem signedCount_newArcs (k : Fin 3) {v w : Fin 5} (hv : v ≠ missedNew k) :
    signedCount (m.newArcs γ k v w) = newCount (fun j v w => signedCount (m.oldArcs γ j v w))
      (fun v w => signedCount ((m.oldArcs γ 0 v w).take (m.commonLength γ v w))) k v w := by
  by_cases hv0 : IsPole v
  · by_cases hw0 : IsPole w <;> simp [newArcs, newCount, hv0, hw0, signedCount]
  by_cases hw0 : IsPole w
  · obtain ⟨he, -, hev, -⟩ := thirdEquator_spec (missedNew k) v (missedNew_not_isPole k) hv0 hv
    simp only [newArcs, newCount, if_neg hv0, if_pos hw0]
    set e := thirdEquator (missedNew k) v
    set n := m.commonLength γ v e
    have h := congrArg signedCount (List.take_append_drop n (m.oldArcs γ (poleTet w) v e))
    rw [signedCount_append, m.take_oldArcs γ hv0 he hev.symm] at h
    rw [signedCount_append, opposed, signedCount_reverse_not]
    linarith
  · simp only [newArcs, newCount, if_neg hv0, if_neg hw0]

/-- The turning numbers of an induced multicurve and the given one satisfy the six relations. -/
theorem bipyramidRelation_turningNumber {γ' : T'.NormalMulticurve} (h : m.IsInduced γ γ') :
    BipyramidRelation (fun i c => γ.turningNumber (m.oldTet i.rev) (m.oldCoord i c))
      (fun k c => γ'.turningNumber (m.newTet k) (m.newCoord k c)) := by
  have hsign := γ'.sign_perm
  rw [h.eq (m.isInduced_induced γ hsign)]
  have hS (i : Fin 2) (c : Fin 3) :
      γ.turningNumber (m.oldTet i.rev) (m.oldCoord i c) =
        oppositeSum (fun v w => signedCount (m.oldArcs γ i.rev v w)) (oldNames i c) := by
    rw [m.oldCoord_apply]
    refine (γ.turningNumber_pairIndex _ (m.injective_oldVertex_names i c)).trans ?_
    simp only [oppositeSum, NormalMulticurve.cornerTurning, oldArcs]
  have hS' (k : Fin 3) (c : Fin 3) :
      (m.induced γ hsign).turningNumber (m.newTet k) (m.newCoord k c) =
        oppositeSum (newCount (fun j v w => signedCount (m.oldArcs γ j v w))
          (fun v w => signedCount ((m.oldArcs γ 0 v w).take (m.commonLength γ v w))) k)
          (newNames k c) := by
    rw [m.newCoord_apply]
    refine ((m.induced γ hsign).turningNumber_pairIndex _
      (m.injective_newVertex_names k c)).trans ?_
    have hC {a b : Fin 4} (hab : a ≠ b) :
        signedCount (m.inducedArcs γ (m.newTet k) (m.newVertex k (newNames k c a))
          (m.newVertex k (newNames k c b))) =
        newCount (fun j v w => signedCount (m.oldArcs γ j v w))
          (fun v w => signedCount ((m.oldArcs γ 0 v w).take (m.commonLength γ v w))) k
          (newNames k c a) (newNames k c b) := by
      rw [m.inducedArcs_newTet γ k ((m.injective_newVertex_names k c).ne hab),
        m.newLabel_newVertex (newNames_ne k c a), m.newLabel_newVertex (newNames_ne k c b),
        m.signedCount_newArcs γ k (newNames_ne k c a)]
    simp only [NormalMulticurve.cornerTurning, induced, oppositeSum]
    rw [hC (by decide), hC (by decide), hC (by decide), hC (by decide)]
  simp only [hS, hS']
  refine bipyramidRelation_count (fun j v w => signedCount (m.oldArcs γ j v w))
    (fun v w => signedCount ((m.oldArcs γ 0 v w).take (m.commonLength γ v w))) (fun v x y hv hx hy h1 h2 h3 => ?_)
    fun v x y hv hx hy h1 h2 h3 => signedCount_take_add
      (m.crossing_oldArcs_zero_one γ hv hx hy h1 h2 h3)
  have h := congrArg signedCount (m.crossing_oldArcs_zero_one γ hv hx hy h1 h2 h3)
  simp only [crossing, opposed, signedCount_append, signedCount_reverse_not] at h
  linarith

/-- The turning numbers outside the bipyramid are kept. -/
theorem turningNumber_keep {γ' : T'.NormalMulticurve} (h : m.IsInduced γ γ')
    (t : {t : T.Tet // t ∉ Set.range m.oldTet}) :
    γ'.turningNumber (m.keep t).1 = γ.turningNumber t.1 := by
  funext j
  simp only [NormalMulticurve.turningNumber, NormalMulticurve.cornerTurning, h.1 t]

end TwoThreeMove

end TuraevViro.GluedTetrahedra

end

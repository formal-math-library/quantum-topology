/-
Retracts of the models of Rouquier complexes: the term in which every letter is a wide edge.
-/
import Canon.Lemmas.Soergel.Rasmussen.TowerMap
import Canon.Lemmas.Soergel.Rasmussen.TowerSum

/-!
# The top term of the model of a Rouquier complex, and retracts from homotopy equivalences

The model of the Rouquier complex of a braid word `x` is, as a bimodule, the sum of the towers of
Bott–Samelson functors of the sublists of the letters of `x`. The tower of all letters, the term
in which every letter is a wide edge, is a summand on which the differential has no component
to itself. This file proves that it is concentrated, in the sense of
`Soergel.BimoduleComplex.IsConcentrated`, when the towers of the proper sublists are and the
model is homotopy equivalent to the model of a word all of whose sublists have concentrated
towers.

## Main definitions

* `Soergel.BimoduleComplex.IsBimodLinear`: a linear map commutes with the multiplications by the
  variables.
* `Soergel.BimoduleComplex.IsMinusBoundary`: a Koszul chain is an exterior product of a cycle up
  to a boundary.
* `Soergel.BimoduleComplex.IsTopSummand`: a summand by bimodule maps on which the differential
  has no component to itself and whose complement is concentrated.

## Main results

* `Soergel.BimoduleComplex.isTopSummand_bsOn_modelOn`: the term of a word in which every letter
  is a wide edge is such a summand of the model of the word, over any tower.
* `Soergel.BimoduleComplex.IsTopSummand.isConcentrated_of_htpyData`: such a summand of a complex
  that is homotopy equivalent to a concentrated complex is concentrated.
* `Soergel.BimoduleComplex.isConcentrated_bsOn_of_htpyEquiv`: the tower of a word is
  concentrated when the towers of its proper sublists are and its model is homotopy equivalent
  to the model of a word whose sublists have concentrated towers.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-! ### Maps that commute with the multiplications by the variables -/

/-- The linear map `φ` between the modules of two complexes of bimodules commutes with the left
and the right multiplications by the variables. No condition on the gradings or on the
differentials is made. -/
def IsBimodLinear (M M' : BimoduleComplex k n) (φ : M.carrier →ₗ[k] M'.carrier) : Prop :=
  (∀ i x, φ (M.xl i x) = M'.xl i (φ x)) ∧ ∀ i x, φ (M.xr i x) = M'.xr i (φ x)

namespace IsBimodLinear

variable {M M' M'' : BimoduleComplex k n}

/-- The identity commutes with the multiplications by the variables. -/
theorem id (M : BimoduleComplex k n) : IsBimodLinear M M LinearMap.id :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The differential of a complex of bimodules commutes with the multiplications by the
variables. -/
theorem d (M : BimoduleComplex k n) : IsBimodLinear M M M.d :=
  ⟨M.d_xl_apply, M.d_xr_apply⟩

/-- A composite of two maps that commute with the multiplications by the variables commutes
with them. -/
theorem comp {ψ : M'.carrier →ₗ[k] M''.carrier} {φ : M.carrier →ₗ[k] M'.carrier}
    (hψ : IsBimodLinear M' M'' ψ) (hφ : IsBimodLinear M M' φ) : IsBimodLinear M M'' (ψ ∘ₗ φ) :=
  ⟨fun i x => by rw [LinearMap.comp_apply, hφ.1, hψ.1, LinearMap.comp_apply],
    fun i x => by rw [LinearMap.comp_apply, hφ.2, hψ.2, LinearMap.comp_apply]⟩

/-- A difference of two maps that commute with the multiplications by the variables commutes
with them. -/
theorem sub {φ ψ : M.carrier →ₗ[k] M'.carrier} (hφ : IsBimodLinear M M' φ)
    (hψ : IsBimodLinear M M' ψ) : IsBimodLinear M M' (φ - ψ) :=
  ⟨fun i x => by rw [LinearMap.sub_apply, hφ.1, hψ.1, LinearMap.sub_apply, map_sub],
    fun i x => by rw [LinearMap.sub_apply, hφ.2, hψ.2, LinearMap.sub_apply, map_sub]⟩

/-- A homogeneous bimodule map commutes with the multiplications by the variables. -/
theorem of_isBimodHom {a b : ℤ} {φ : M.carrier →ₗ[k] M'.carrier} (hφ : IsBimodHom M M' a b φ) :
    IsBimodLinear M M' φ :=
  ⟨hφ.xl, hφ.xr⟩

/-- The map induced on the towers of a list of generators by a map that commutes with the
multiplications by the variables commutes with them. -/
theorem bsOnMap {φ : M.carrier →ₗ[k] M'.carrier} (hφ : IsBimodLinear M M' φ)
    (u : List (Fin (n - 1))) : IsBimodLinear (bsOn u M) (bsOn u M') (bsOnMap u φ) :=
  ⟨fun i x => bsOnMap_xl u (fun _ => True) (fun _ _ => Iff.rfl) (fun p _ y => hφ.1 p y) i trivial x,
    fun i x => bsOnMap_xr u i (fun y => hφ.2 i y) x⟩

variable {φ : M.carrier →ₗ[k] M'.carrier}

/-- A map that commutes with the multiplications by the variables commutes with the operators
`θ_i`. -/
theorem theta (hφ : IsBimodLinear M M' φ) (i : Fin n) (x : M.carrier) :
    φ (M.theta i x) = M'.theta i (φ x) :=
  map_theta φ i (hφ.1 i) (hφ.2 i) x

/-- A map that commutes with the multiplications by the variables commutes with the operators
`π_i`. -/
theorem arcOp (hφ : IsBimodLinear M M' φ) (N : ℕ) (i : Fin n) (x : M.carrier) :
    φ (M.arcOp N i x) = M'.arcOp N i (φ x) :=
  map_arcOp φ N i (hφ.1 i) (hφ.2 i) x

/-- A map that commutes with the multiplications by the variables, applied to every member of
a Koszul chain, commutes with the Koszul differential. -/
theorem hochschildDiff (hφ : IsBimodLinear M M' φ) (y : Finset (Fin n) → M.carrier) :
    M'.hochschildDiff (fun I => φ (y I)) = fun I => φ (M.hochschildDiff y I) :=
  funext fun J => koszulDiff_comp M.theta M'.theta φ hφ.theta y J

/-- A map that commutes with the multiplications by the variables, applied to every member of
a Koszul chain, commutes with the exterior multiplication by the operators `π_i`. -/
theorem dMinus (hφ : IsBimodLinear M M' φ) (N : ℕ) (y : Finset (Fin n) → M.carrier) :
    M'.dMinus N (fun I => φ (y I)) = fun I => φ (M.dMinus N y I) :=
  koszulWedge_compLeft_of_comm (M.arcOp N) (M'.arcOp N) φ (hφ.arcOp N) y

end IsBimodLinear

/-! ### Chains that are exterior products of cycles up to boundaries -/

/-- The Koszul chain `t` is the sum of the exterior product of a cycle of the Koszul
differential with the operators `π_i` and of a boundary: its class in the homology of the
Koszul differential lies in the image of the map induced by the exterior multiplication. -/
def IsMinusBoundary (M : BimoduleComplex k n) (N : ℕ) (t : Finset (Fin n) → M.carrier) : Prop :=
  ∃ y u : Finset (Fin n) → M.carrier,
    M.hochschildDiff y = 0 ∧ t = M.dMinus N y + M.hochschildDiff u

namespace IsMinusBoundary

variable {M M' : BimoduleComplex k n} {N : ℕ}

/-- The image of such a chain under a map that commutes with the multiplications by the
variables is again one. -/
theorem map {φ : M.carrier →ₗ[k] M'.carrier} (hφ : IsBimodLinear M M' φ)
    {t : Finset (Fin n) → M.carrier} (ht : M.IsMinusBoundary N t) :
    M'.IsMinusBoundary N fun I => φ (t I) := by
  obtain ⟨y, u, hy, rfl⟩ := ht
  refine ⟨fun I => φ (y I), fun I => φ (u I), ?_, ?_⟩
  · rw [hφ.hochschildDiff, hy]
    exact funext fun I => map_zero φ
  · rw [hφ.dMinus, hφ.hochschildDiff]
    exact funext fun I => map_add φ _ _

/-- A difference of two such chains is again one. -/
theorem sub {t t' : Finset (Fin n) → M.carrier} (ht : M.IsMinusBoundary N t)
    (ht' : M.IsMinusBoundary N t') : M.IsMinusBoundary N (t - t') := by
  obtain ⟨y, u, hy, rfl⟩ := ht
  obtain ⟨y', u', hy', rfl⟩ := ht'
  refine ⟨y - y', u - u', ?_, ?_⟩
  · rw [map_sub, hy, hy', sub_zero]
  · rw [map_sub, map_sub]
    abel

/-- A sum of two such chains is again one. -/
theorem add {t t' : Finset (Fin n) → M.carrier} (ht : M.IsMinusBoundary N t)
    (ht' : M.IsMinusBoundary N t') : M.IsMinusBoundary N (t + t') := by
  obtain ⟨y, u, hy, rfl⟩ := ht
  obtain ⟨y', u', hy', rfl⟩ := ht'
  refine ⟨y + y', u + u', ?_, ?_⟩
  · rw [map_add, hy, hy', add_zero]
  · rw [map_add, map_add]
    abel

end IsMinusBoundary

/-- The hypotheses of concentration pass to the image of a chain under a map that commutes
with the multiplications by the variables: the support on the sets of `c` indices, being a
cycle of the Koszul differential, and having an exterior product that is a boundary. -/
theorem IsBimodLinear.map_cycle {M M' : BimoduleComplex k n} {φ : M.carrier →ₗ[k] M'.carrier}
    (hφ : IsBimodLinear M M' φ) {N c : ℕ} {t : Finset (Fin n) → M.carrier}
    (ht : ∀ I, I.card ≠ c → t I = 0) (hδ : M.hochschildDiff t = 0)
    (hν : M.dMinus N t ∈ LinearMap.range M.hochschildDiff) :
    (∀ I, I.card ≠ c → φ (t I) = 0) ∧ M'.hochschildDiff (fun I => φ (t I)) = 0 ∧
      M'.dMinus N (fun I => φ (t I)) ∈ LinearMap.range M'.hochschildDiff := by
  obtain ⟨s, hs⟩ := hν
  refine ⟨fun I hI => by rw [ht I hI, map_zero], ?_, fun I => φ (s I), ?_⟩
  · rw [hφ.hochschildDiff, hδ]
    exact funext fun I => map_zero φ
  · rw [hφ.hochschildDiff, hs, hφ.dMinus]

/-- A concentrated complex of bimodules: every cycle of the Koszul differential supported on
the sets of `c < n` indices whose exterior product is a boundary is an exterior product of a
cycle up to a boundary. -/
theorem IsConcentrated.isMinusBoundary {M : BimoduleComplex k n} {N : ℕ}
    (h : M.IsConcentrated N) {c : ℕ} (hc : c < n) {t : Finset (Fin n) → M.carrier}
    (ht : ∀ I, I.card ≠ c → t I = 0) (hδ : M.hochschildDiff t = 0)
    (hν : M.dMinus N t ∈ LinearMap.range M.hochschildDiff) : M.IsMinusBoundary N t :=
  h c hc t ht hδ hν

/-! ### Top summands -/

/-- The complex `T` is a top summand of the complex `X` for the exponent `N + 1`: there are an
inclusion `i : T → X` and a projection `p : X → T` with `p ∘ i = 1` that commute with the
multiplications by the variables, the differential of `X` has no component from `T` to itself,
and the complement of `T` is concentrated: a cycle of the Koszul differential with values in the
kernel of `p`, supported on the sets of `c < n` indices, whose exterior product is a boundary is
an exterior product of a cycle up to a boundary. -/
def IsTopSummand (N : ℕ) (T X : BimoduleComplex k n) : Prop :=
  ∃ (i : T.carrier →ₗ[k] X.carrier) (p : X.carrier →ₗ[k] T.carrier),
    (∀ t, p (i t) = t) ∧
    (∀ r t, i (T.xl r t) = X.xl r (i t)) ∧
    (∀ r t, i (T.xr r t) = X.xr r (i t)) ∧
    (∀ r m, p (X.xl r m) = T.xl r (p m)) ∧
    (∀ r m, p (X.xr r m) = T.xr r (p m)) ∧
    (∀ t, p (X.d (i t)) = 0) ∧
    ∀ c : ℕ, c < n → ∀ y : Finset (Fin n) → X.carrier,
      (∀ I, I.card ≠ c → y I = 0) → (∀ I, p (y I) = 0) →
      X.hochschildDiff y = 0 →
      X.dMinus N y ∈ LinearMap.range X.hochschildDiff →
      ∃ y₁ u₁ : Finset (Fin n) → X.carrier,
        X.hochschildDiff y₁ = 0 ∧ y = X.dMinus N y₁ + X.hochschildDiff u₁

/-- A complex with zero differential is a top summand of itself. -/
theorem isTopSummand_self (N : ℕ) {X : BimoduleComplex k n} (hX : X.d = 0) :
    IsTopSummand N X X := by
  refine ⟨LinearMap.id, LinearMap.id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun t => ?_, fun c _ y _ hy _ _ => ⟨0, 0, map_zero _, ?_⟩⟩
  · rw [hX]
    rfl
  · rw [map_zero, map_zero, add_zero]
    exact funext hy

/-- If `X` is the sum of `A` and `B` by maps that commute with the multiplications by the
variables, the differential of `X` has the differential of `A` as its component from `A` to
itself, and `B` is concentrated, then a top summand of `A` is a top summand of `X`. -/
theorem IsTopSummand.of_sum {N : ℕ} {T A B X : BimoduleComplex k n}
    {jA : A.carrier →ₗ[k] X.carrier} {qA : X.carrier →ₗ[k] A.carrier}
    {jB : B.carrier →ₗ[k] X.carrier} {qB : X.carrier →ₗ[k] B.carrier}
    (hjA : IsBimodLinear A X jA) (hqA : IsBimodLinear X A qA) (hjB : IsBimodLinear B X jB)
    (hqB : IsBimodLinear X B qB) (hqj : ∀ a, qA (jA a) = a)
    (hsum : ∀ x, jA (qA x) + jB (qB x) = x) (hd : ∀ a, qA (X.d (jA a)) = A.d a)
    (hT : IsTopSummand N T A) (hB : B.IsConcentrated N) : IsTopSummand N T X := by
  obtain ⟨i, p, hpi, hil, hir, hpl, hpr, hpd, hker⟩ := hT
  refine ⟨jA ∘ₗ i, p ∘ₗ qA, fun t => ?_, fun r t => ?_, fun r t => ?_, fun r m => ?_,
    fun r m => ?_, fun t => ?_, fun c hc y hy hpy hδ hν => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hqj, hpi]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hil, hjA.1]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hir, hjA.2]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hqA.1, hpl]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hqA.2, hpr]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hd, hpd]
  · obtain ⟨hyA, hδA, hνA⟩ := hqA.map_cycle hy hδ hν
    obtain ⟨hyB, hδB, hνB⟩ := hqB.map_cycle hy hδ hν
    have h1 : A.IsMinusBoundary N fun I => qA (y I) :=
      hker c hc (fun I => qA (y I)) hyA hpy hδA hνA
    have h2 : B.IsMinusBoundary N fun I => qB (y I) := hB.isMinusBoundary hc hyB hδB hνB
    have h3 := (h1.map hjA).add (h2.map hjB)
    have e : ((fun I => jA (qA (y I))) + fun I => jB (qB (y I))) = y := funext fun I => hsum (y I)
    rw [e] at h3
    exact h3

/-- The differential of a tower over a complex with zero differential is zero. -/
theorem bsOn_d_eq_zero {Z : BimoduleComplex k n} (hZ : Z.d = 0) (v : List (Fin (n - 1))) :
    (bsOn v Z).d = 0 := by
  rw [bsOn_d_eq_bsOnMap, hZ]
  have h := bsOnMap_sub v (0 : Z.carrier →ₗ[k] Z.carrier) 0
  rwa [sub_zero, sub_self] at h

/-- The towers of a sum: if `X` is the sum of `A` and `B` by maps that commute with the
multiplications by the variables, the differential of `X` has the differential of `A` as its
component from `A` to itself, and the tower of `B` is concentrated, then a top summand of the
tower of `A` is a top summand of the tower of `X`. -/
theorem IsTopSummand.bsOn_of_sum {N : ℕ} {T A B X : BimoduleComplex k n} (v : List (Fin (n - 1)))
    {jA : A.carrier →ₗ[k] X.carrier} {qA : X.carrier →ₗ[k] A.carrier}
    {jB : B.carrier →ₗ[k] X.carrier} {qB : X.carrier →ₗ[k] B.carrier}
    (hjA : IsBimodLinear A X jA) (hqA : IsBimodLinear X A qA) (hjB : IsBimodLinear B X jB)
    (hqB : IsBimodLinear X B qB) (hqj : qA ∘ₗ jA = LinearMap.id)
    (hsum : jA ∘ₗ qA + jB ∘ₗ qB = LinearMap.id) (hd : qA ∘ₗ X.d ∘ₗ jA = A.d)
    (hT : IsTopSummand N T (bsOn v A)) (hB : (bsOn v B).IsConcentrated N) :
    IsTopSummand N T (bsOn v X) := by
  refine IsTopSummand.of_sum (hjA.bsOnMap v) (hqA.bsOnMap v) (hjB.bsOnMap v) (hqB.bsOnMap v)
    (fun a => ?_) (fun x => ?_) (fun a => ?_) hT hB
  · rw [← LinearMap.comp_apply, ← bsOnMap_comp, hqj, bsOnMap_id]
    rfl
  · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.add_apply, ← bsOnMap_comp,
      ← bsOnMap_comp, ← bsOnMap_add, hsum, bsOnMap_id]
    rfl
  · rw [bsOn_d_eq_bsOnMap, bsOn_d_eq_bsOnMap, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← bsOnMap_comp, ← bsOnMap_comp, LinearMap.comp_assoc, hd]

/-- The term of a word in which every letter is a wide edge is a top summand of the model of
the word, over any tower, when the towers of the proper sublists of the word are
concentrated. -/
theorem isTopSummand_bsOn_modelOn (N : ℕ) (Z : BimoduleComplex k n) (hZ : Z.d = 0)
    (x : List (Fin (n - 1) × Bool)) :
    ∀ v : List (Fin (n - 1)),
      (∀ u : List (Fin (n - 1)), u.Sublist (x.map Prod.fst) → u ≠ x.map Prod.fst →
        (bsOn (v ++ u) Z).IsConcentrated N) →
      IsTopSummand N (bsOn (v ++ x.map Prod.fst) Z) (bsOn v (modelOn x Z)) := by
  induction x with
  | nil =>
    intro v _
    rw [List.map_nil, List.append_nil]
    exact isTopSummand_self N (bsOn_d_eq_zero hZ v)
  | cons l w ih =>
    intro v h
    obtain ⟨i, ε⟩ := l
    have hB : (bsOn v (modelOn w Z)).IsConcentrated N :=
      isConcentrated_bsOn_modelOn N Z w v fun u hu => h u (hu.cons i) fun heq => by
        have hlen := hu.length_le
        rw [heq] at hlen
        simp at hlen
    have hT : IsTopSummand N (bsOn (v ++ i :: w.map Prod.fst) Z)
        (bsOn v (Bfun (lo n i) (hi n i) (modelOn w Z))) := by
      have key := ih (v ++ [i]) fun u hu hne => by
        rw [List.append_assoc, List.singleton_append]
        exact h (i :: u) (hu.cons_cons i) (by simpa using hne)
      rw [List.append_assoc, List.singleton_append, bsOn_append v [i]] at key
      exact key
    cases ε
    · exact IsTopSummand.bsOn_of_sum v
        (A := Bfun (lo n i) (hi n i) (modelOn w Z)) (B := modelOn w Z)
        (X := Fm (lo n i) (hi n i) (modelOn w Z))
        (jA := twist.inr) (qA := twist.snd)
        (jB := twist.inl ∘ₗ shiftIn 1 (-1) (modelOn w Z))
        (qB := shiftOut 1 (-1) (modelOn w Z) ∘ₗ twist.fst)
        ⟨fun r a => Prod.ext (map_zero ((shift 1 (-1) (modelOn w Z)).xl r)).symm rfl,
          fun r a => Prod.ext (map_zero ((shift 1 (-1) (modelOn w Z)).xr r)).symm rfl⟩
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        ⟨fun r a => Prod.ext rfl (map_zero ((Bfun (lo n i) (hi n i) (modelOn w Z)).xl r)).symm,
          fun r a => Prod.ext rfl (map_zero ((Bfun (lo n i) (hi n i) (modelOn w Z)).xr r)).symm⟩
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        (LinearMap.ext fun _ => rfl)
        (LinearMap.ext fun u => Prod.ext (zero_add _) (add_zero _))
        (LinearMap.ext fun a => by
          show (fmMap (lo n i) (hi n i) (modelOn w Z)).toFun 0 +
            (Bfun (lo n i) (hi n i) (modelOn w Z)).d a = _
          rw [map_zero, zero_add])
        hT hB
    · exact IsTopSummand.bsOn_of_sum v
        (A := Bfun (lo n i) (hi n i) (modelOn w Z)) (B := modelOn w Z)
        (X := Fp (lo n i) (hi n i) (modelOn w Z))
        (jA := twist.inl) (qA := twist.fst)
        (jB := twist.inr ∘ₗ shiftIn (-1) 1 (modelOn w Z))
        (qB := shiftOut (-1) 1 (modelOn w Z) ∘ₗ twist.snd)
        ⟨fun r a => Prod.ext rfl (map_zero ((shift (-1) 1 (modelOn w Z)).xl r)).symm,
          fun r a => Prod.ext rfl (map_zero ((shift (-1) 1 (modelOn w Z)).xr r)).symm⟩
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        ⟨fun r a => Prod.ext (map_zero ((Bfun (lo n i) (hi n i) (modelOn w Z)).xl r)).symm rfl,
          fun r a => Prod.ext (map_zero ((Bfun (lo n i) (hi n i) (modelOn w Z)).xr r)).symm rfl⟩
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        (LinearMap.ext fun _ => rfl)
        (LinearMap.ext fun u => Prod.ext (add_zero _) (zero_add _))
        (LinearMap.ext fun _ => rfl)
        hT hB

/-- A top summand of a complex that is homotopy equivalent to a concentrated complex is
concentrated. With the maps `f`, `g` and the homotopy `h` of the equivalence, and the inclusion
`i` and the projection `p` of the summand, the identity of the summand is
`(p g) (f i) - (p d) (1 - i p) (h i) - (p h) (1 - i p) (d i)`: the first term factors through
the concentrated complex and the other two through chains with values in the kernel of `p`. -/
theorem IsTopSummand.isConcentrated_of_htpyData {N : ℕ} {T X X' : BimoduleComplex k n}
    (hT : IsTopSummand N T X) (e : HtpyData X X') (hX' : X'.IsConcentrated N) :
    T.IsConcentrated N := by
  obtain ⟨i, p, hpi, hil, hir, hpl, hpr, hpd, hker⟩ := hT
  have hi : IsBimodLinear T X i := ⟨hil, hir⟩
  have hp : IsBimodLinear X T p := ⟨hpl, hpr⟩
  have hf := IsBimodLinear.of_isBimodHom e.hf
  have hg := IsBimodLinear.of_isBimodHom e.hg
  have hh := IsBimodLinear.of_isBimodHom e.hh
  have hd := IsBimodLinear.d X
  have hq : IsBimodLinear X X (LinearMap.id - i ∘ₗ p) := (IsBimodLinear.id X).sub (hi.comp hp)
  have hpq : ∀ m : X.carrier, p ((LinearMap.id - i ∘ₗ p : X.carrier →ₗ[k] X.carrier) m) = 0 := by
    intro m
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub, hpi, sub_self]
  intro c hc t ht hδ hν
  obtain ⟨h1a, h1b, h1c⟩ := (hf.comp hi).map_cycle ht hδ hν
  obtain ⟨h2a, h2b, h2c⟩ := (hq.comp (hh.comp hi)).map_cycle ht hδ hν
  obtain ⟨h3a, h3b, h3c⟩ := (hq.comp (hd.comp hi)).map_cycle ht hδ hν
  have k1 := (hX'.isMinusBoundary hc h1a h1b h1c).map (hp.comp hg)
  have k2 : X.IsMinusBoundary N fun I => ((LinearMap.id - i ∘ₗ p) ∘ₗ e.h ∘ₗ i) (t I) :=
    hker c hc _ h2a (fun I => hpq _) h2b h2c
  have k3 : X.IsMinusBoundary N fun I => ((LinearMap.id - i ∘ₗ p) ∘ₗ X.d ∘ₗ i) (t I) :=
    hker c hc _ h3a (fun I => hpq _) h3b h3c
  have key := (k1.sub (k2.map (hp.comp hd))).sub (k3.map (hp.comp hh))
  have e0 : ((fun I => (p ∘ₗ e.g) ((e.f ∘ₗ i) (t I))) -
      (fun I => (p ∘ₗ X.d) (((LinearMap.id - i ∘ₗ p) ∘ₗ e.h ∘ₗ i) (t I)))) -
      (fun I => (p ∘ₗ e.h) (((LinearMap.id - i ∘ₗ p) ∘ₗ X.d ∘ₗ i) (t I))) = t := by
    funext I
    have hgf := congrArg p (e.gf (i (t I)))
    rw [map_sub, hpi, map_add] at hgf
    simp only [Pi.sub_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_sub, hpd, map_zero, sub_zero]
    rw [sub_sub, ← hgf]
    abel
  rw [e0] at key
  exact key

/-- Retracts from a homotopy equivalence: if the models of the Rouquier complexes of two words
are homotopy equivalent, the towers of all sublists of the second word are concentrated and so
are the towers of the proper sublists of the first word, then the tower of the first word is
concentrated. -/
theorem isConcentrated_bsOn_of_htpyEquiv (N : ℕ) (x x' : List (Fin (n - 1) × Bool))
    (e : HtpyEquiv (rouquierModel k n x) (rouquierModel k n x'))
    (h' : ∀ u : List (Fin (n - 1)), u.Sublist (x'.map Prod.fst) →
      (bsOn u (regular k n)).IsConcentrated N)
    (h : ∀ u : List (Fin (n - 1)), u.Sublist (x.map Prod.fst) → u ≠ x.map Prod.fst →
      (bsOn u (regular k n)).IsConcentrated N) :
    (bsOn (x.map Prod.fst) (regular k n)).IsConcentrated N := by
  obtain ⟨e⟩ := e
  have hT : IsTopSummand N (bsOn (x.map Prod.fst) (regular k n)) (rouquierModel k n x) :=
    isTopSummand_bsOn_modelOn N (regular k n) rfl x [] h
  exact hT.isConcentrated_of_htpyData e (isConcentrated_bsOn_modelOn N (regular k n) x' [] h')

end BimoduleComplex

end Soergel

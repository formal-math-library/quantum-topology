/-
Orientations of discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Positive
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Theory

/-!
# Orientations of discs

The determinant line of a disc has degree `1 - k` if the disc has `k` outgoing boundaries. Discs
with one outgoing boundary have no cohomology relative to it, so they have a standard orientation.
The constant function `1` gives an orientation of the discs without outgoing boundaries.

## Main statements

* `StatementNotions.OpenModuli.SurfaceFamily.degree_of_simplyConnected`
* `StatementNotions.OpenModuli.SurfaceFamily.exists_isOne`
* `StatementNotions.OpenModuli.SurfaceFamily.exists_isPositive`
* `StatementNotions.OpenModuli.SurfaceFamily.Glues.isOne`, `Glues.isPositive_of_left`
-/

open ChainFactorization Set Topology Function DetCohomology

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Pair

variable {S H : Type u} [TopologicalSpace S] [TopologicalSpace H] {A : Set S}

/-- The cohomology of a space relative to a subspace vanishes if they have the same components and
all paths between the same points are homotopic. -/
theorem isQuis_zeroApprox_of_joined (h₁ : ∀ x, ∃ a ∈ A, Joined a x)
    (h₂ : ∀ a ∈ A, ∀ b ∈ A, Joined a b → JoinedIn A a b)
    (h₃ : ∀ {x y : S} (p q : Path x y), p.Homotopic q) : (zeroApprox (relCoboundary A)).IsQuis := by
  refine isQuis_zeroApprox_iff.2 ⟨(injective_iff_map_eq_zero _).2 fun m hm =>
    Subtype.ext (funext fun x => ?_), fun c => ?_⟩
  · obtain ⟨a, ha, ⟨p⟩⟩ := h₁ x
    exact (eq_of_relCoboundary_eq_zero hm p).trans (m.2 a ha)
  · choose a ha p using h₁
    refine ⟨⟨fun x => c.1 _ _ (p x).some, fun x hx => ?_⟩,
      Subtype.ext (funext fun x => funext fun y => funext fun q => ?_)⟩
    · obtain ⟨r, hr⟩ := h₂ _ (ha x) x hx (p x)
      exact (c.2.homotopic (h₃ _ r)).trans (c.2.eq_zero r hr)
    · obtain ⟨r, hr⟩ := h₂ _ (ha x) _ (ha y) ⟨((p x).some.trans q).trans (p y).some.symm⟩
      have h := c.2.homotopic (h₃ ((p x).some.trans q) (r.trans (p y).some))
      rw [c.2.trans, c.2.trans, c.2.eq_zero r hr, zero_add] at h
      exact sub_eq_iff_eq_add'.2 h.symm

/-- The cohomology of a simply connected space relative to `K` disjoint connected open sets has the
Euler characteristic `1 - K`. -/
theorem exists_res_of_simplyConnected [SimplyConnectedSpace S] [PathConnectedSpace H] {K : ℕ}
    {a : Fin K → C(H, S)} (ha : ∀ k, IsOpenEmbedding (a k))
    (hne : ∀ k l, k ≠ l → ∀ p q, a k p ≠ a l q) (hA : ∀ q, q ∈ A ↔ ∃ k p, a k p = q) :
    ∃ r : Res (relCoboundary A), r.1.cx.rk₀ = 1 ∧ r.1.cx.rk₁ = K := by
  let q₀ : S := Classical.arbitrary S
  let p₀ : H := Classical.arbitrary H
  let u : Fin K × H → S := fun p => a p.1 p.2
  have hu : Injective u := fun p q h => by
    have h₁ : p.1 = q.1 := by_contra fun h' => hne _ _ h' _ _ h
    refine Prod.ext h₁ ((ha p.1).injective (h.trans ?_))
    rw [h₁]
  let F : (Fin K → ℤ) →ₗ[ℤ] S → ℤ :=
    (ExtendByZero.linearMap ℤ u).comp (LinearMap.funLeft ℤ ℤ Prod.fst)
  have hF : ∀ y k p, F y (a k p) = y k := fun y k p => hu.extend_apply _ _ (k, p)
  have hF' : ∀ y q, q ∉ A → F y q = 0 := fun y q hq =>
    extend_apply' _ _ _ fun ⟨p, hp⟩ => hq ((hA q).2 ⟨p.1, p.2, hp⟩)
  have hF₁ : ∀ q ∈ A, F 1 q = 1 := fun q hq => by
    obtain ⟨k, p, rfl⟩ := (hA q).1 hq
    exact hF _ k p
  have hc : ∀ y, IsRelCocycle A fun q r _ => F y q - F y r := fun y => by
    let c := relCoboundary ∅ ⟨-F y, fun _ hx => absurd hx (notMem_empty _)⟩
    have e : c.1 = fun q r _ => F y q - F y r := funext fun q => funext fun r => funext fun _ =>
      neg_sub_neg _ _
    rw [← e]
    refine ⟨c.2.trans, c.2.homotopic, fun p hp => c.2.eq_zero_of_iUnion
      (W := fun k => range (a k)) (fun k => (ha k).isOpen_range) (fun q hq => ?_)
        (fun k x y p _ hp => ?_) p hp⟩
    · obtain ⟨k, p, hp⟩ := (hA q).1 hq
      exact mem_iUnion.2 ⟨k, p, hp⟩
    · obtain ⟨x', hx⟩ := hp 0
      obtain ⟨y', hy⟩ := hp 1
      rw [p.source] at hx
      rw [p.target] at hy
      subst hx hy
      rw [e]
      exact sub_eq_zero.2 ((hF y k x').trans (hF y k y').symm)
  let G : (S → ℤ) →ₗ[ℤ] ∀ x y : S, Path x y → ℤ :=
    .pi fun q => .pi fun r => .pi fun _ => .proj q - .proj r
  let D : Matrix (Fin K) (Fin 1) ℤ := .of fun _ _ => 1
  have hD : ∀ x, D.mulVec x = x 0 • 1 := fun x => funext fun k => by
    simp [D, Matrix.mulVec, dotProduct]
  let m : relFunctions A := ⟨1 - F 1, fun q hq => sub_eq_zero.2 (hF₁ q hq).symm⟩
  refine ⟨⟨⟨⟨1, K, D⟩, (LinearMap.proj 0).smulRight m, (G.comp F).codRestrict _ hc, fun x => ?_⟩,
    fun x hx hx' => ?_, fun n hn => ?_, fun y n hy => ?_, fun c => ?_⟩, rfl, rfl⟩
  · refine Subtype.ext (funext fun q => funext fun r => funext fun _ => ?_)
    change x 0 * (1 - F 1 r) - x 0 * (1 - F 1 q) = F (D.mulVec x) q - F (D.mulVec x) r
    rw [hD, map_smul]
    change _ = x 0 * _ - x 0 * _
    ring
  · have h : x 0 = 0 := by
      by_cases hq : q₀ ∈ A
      · obtain ⟨k, -⟩ := (hA q₀).1 hq
        simpa using congrFun ((hD x).symm.trans hx) k
      · have h := congrFun (congrArg Subtype.val hx') q₀
        change x 0 * (1 - F 1 q₀) = 0 at h
        rwa [hF' 1 q₀ hq, sub_zero, mul_one] at h
    exact funext fun i => (congrArg x (Subsingleton.elim i 0)).trans h
  · have h : ∀ q, n.1 q = n.1 q₀ := fun q =>
      eq_of_relCoboundary_eq_zero hn (PathConnectedSpace.somePath q₀ q)
    refine ⟨fun _ => n.1 q₀, (hD _).trans (funext fun k => ?_), Subtype.ext (funext fun q => ?_)⟩
    · change n.1 q₀ * 1 = 0
      rw [mul_one, ← h (a k p₀)]
      exact n.2 _ ((hA _).2 ⟨k, p₀, rfl⟩)
    · change n.1 q₀ * (1 - F 1 q) = n.1 q
      by_cases hq : q ∈ A
      · rw [n.2 q hq, hF₁ q hq, sub_self, mul_zero]
      · rw [hF' 1 q hq, sub_zero, mul_one, h q]
  · refine ⟨fun _ => n.1 q₀ + F y q₀, (hD _).trans (funext fun k => ?_)⟩
    have h : F y q₀ - F y (a k p₀) = n.1 (a k p₀) - n.1 q₀ := congrFun (congrFun (congrFun
      (congrArg Subtype.val hy) q₀) (a k p₀)) (PathConnectedSpace.somePath _ _)
    rw [hF, n.2 _ ((hA _).2 ⟨k, p₀, rfl⟩)] at h
    change (n.1 q₀ + F y q₀) * 1 = y k
    linarith
  · obtain ⟨f, -, hf⟩ := c.2.exists_primitive q₀
    let y : Fin K → ℤ := fun k => -f (a k p₀)
    refine ⟨y, ⟨f + F y, fun q hq => ?_⟩,
      Subtype.ext (funext fun q => funext fun r => funext fun p => ?_)⟩
    · obtain ⟨k, p, rfl⟩ := (hA q).1 hq
      have h := hf ((PathConnectedSpace.somePath p₀ p).map (a k).continuous)
      rw [c.2.eq_zero _ fun t => (hA _).2 ⟨k, _, rfl⟩] at h
      change f (a k p) + F y (a k p) = 0
      rw [hF]
      exact h.symm
    · change c.1 q r p = F y q - F y r + (f r + F y r - (f q + F y q))
      rw [hf]
      ring

end Pair

namespace SurfaceFamily

variable {L : Type u} {α α' α'' β β' β'' : OpenClosedBoundary L} {n : ℕ} {X : SurfaceFamily α β n}
  {Y : SurfaceFamily α' β' n} {Z : SurfaceFamily α'' β'' n}

/-- The determinant line of a disc with `k` outgoing boundaries has degree `1 - k`. -/
theorem degree_of_simplyConnected (X : SurfaceFamily α β n) [SimplyConnectedSpace X.carrier] :
    X.degree = 1 - β.numOpen := by
  have : SimplyConnectedSpace (ExtendedSimplex n × X.carrier) := SimplyConnectedSpace.prod
  have : SimplyConnectedSpace (ExtendedSimplex n × halfAnnulus) := SimplyConnectedSpace.prod
  obtain ⟨r, h₀, h₁⟩ := exists_res_of_simplyConnected (a := X.outgoingMap)
    (fun k => isOpenEmbedding_totalMap _) X.outgoingMap_ne X.mem_outgoingPart
  rw [degree_eq_of_res r, h₀, h₁, Nat.cast_one]

/-- Surfaces whose components are discs with one outgoing boundary have a standard orientation. -/
theorem exists_isOne (hX : ∀ x : X.carrier, SimplyConnectedSpace (connectedComponent x) ∧
    ∃! k, ∃ b z, X.outgoing k b z ∈ connectedComponent x) : ∃ o : X.Orientation, o.IsOne := by
  have hj : ∀ {b b' : ExtendedSimplex n} {x y : X.carrier}, x ∈ connectedComponent y →
      Joined (b, x) (b', y) := fun {b b' x y} h => by
    have := (hX y).1
    exact ⟨(PathConnectedSpace.somePath b b').prod ((PathConnectedSpace.somePath
      (⟨x, h⟩ : connectedComponent y) ⟨y, mem_connectedComponent⟩).map continuous_subtype_val)⟩
  refine Orientation.exists_isOne (isQuis_zeroApprox_of_joined (fun q => ?_) ?_
    fun {q r} p p' => ?_)
  · obtain ⟨k, ⟨b, z, h⟩, -⟩ := (hX q.2).2
    exact ⟨_, ⟨k, z, rfl⟩, hj h⟩
  · rintro ⟨b, y⟩ ⟨k, z, hz⟩ ⟨b', y'⟩ ⟨k', z', hz'⟩ ⟨p⟩
    obtain rfl : X.outgoing k b z = y := hz
    obtain rfl : X.outgoing k' b' z' = y' := hz'
    have h : X.outgoing k' b' z' ∈ connectedComponent (X.outgoing k b z) :=
      (isPreconnected_range (p.map continuous_snd).continuous).subset_connectedComponent
        ⟨0, (p.map continuous_snd).source⟩ ⟨1, (p.map continuous_snd).target⟩
    obtain rfl := (hX (X.outgoing k b z)).2.unique ⟨b, z, mem_connectedComponent⟩ ⟨b', z', h⟩
    have : SimplyConnectedSpace (ExtendedSimplex n × halfAnnulus) := SimplyConnectedSpace.prod
    exact ⟨(PathConnectedSpace.somePath (b, z) (b', z')).map (X.outgoingMap k).continuous,
      fun t => (X.mem_outgoingPart _).2 ⟨k, _, rfl⟩⟩
  · have := (hX q.2).1
    refine homotopic_of_snd ?_
    have h : ∀ p : Path q r, ∀ t, p.map continuous_snd t ∈ connectedComponent q.2 := fun p t =>
      (isPreconnected_range (p.map continuous_snd).continuous).subset_connectedComponent
        ⟨0, (p.map continuous_snd).source⟩ ⟨t, rfl⟩
    exact (SimplyConnectedSpace.paths_homotopic ((p.map continuous_snd).subtypeMk (h p))
      ((p'.map continuous_snd).subtypeMk (h p'))).map ⟨_, continuous_subtype_val⟩

/-- Discs without outgoing boundaries have a positive orientation. -/
theorem exists_isPositive (X : SurfaceFamily α β n) [SimplyConnectedSpace X.carrier]
    (hβ : β.numOpen = 0) : ∃ o : X.Orientation, o.IsPositive := by
  have : SimplyConnectedSpace (ExtendedSimplex n × X.carrier) := SimplyConnectedSpace.prod
  exact Orientation.exists_isPositive fun _ ⟨k, _⟩ => (finCongr hβ k).elim0

theorem IsPairIso.carries_of_isPositive {Y : SurfaceFamily α' β' n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsPairIso φ) {a : X.Orientation}
    {b : Y.Orientation} (ha : a.IsPositive) (hb : b.IsPositive) : Carries φ a b :=
  h.carries_iff.2 ((hb.map _ fun _ hm _ => hm _).unique ha)

theorem isPositive_comapOrientation {m : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) {a : X.Orientation}
    (ha : a.IsPositive) : (comapOrientation θ a).IsPositive :=
  ha.map _ fun _ hm _ => hm _

section Glues

variable {i : ExtendedSimplex n → X.carrier → Z.carrier}
  {j : ExtendedSimplex n → Y.carrier → Z.carrier} {a : X.Orientation} {b : Y.Orientation}
  {c : Z.Orientation}

theorem Glues.isOne (h : Glues i j a b c) (ha : a.IsOne) (hb : b.IsOne) : c.IsOne := by
  obtain ⟨f, g, h, -, -, H⟩ := h
  exact h.isOne H ha hb

theorem Glues.isPositive_of_left (h : Glues i j a b c) (ha : a.IsOne) (hb : b.IsPositive) :
    c.IsPositive := by
  obtain ⟨f, g, h, -, -, H⟩ := h
  exact h.isPositive_of_left H ha hb

end Glues

end SurfaceFamily

end StatementNotions.OpenModuli

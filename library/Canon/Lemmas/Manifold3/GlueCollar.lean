/-
Changing the twist of a gluing by an isotopy, when the surface has a collar in one piece.
-/
import Canon.Lemmas.Manifold3.GluePieces
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Gluing after isotopic twists

Let two closed pieces `P` and `Q` of a space be glued along a surface `e : S → M` after a twist.
If the surface has a collar in the piece `Q`, an isotopy of the surface extends to a
homeomorphism of `Q` which moves only the collar, so that twists which differ by an isotopy give
homeomorphic spaces.

## Main results

* `Manifold3.GluePieces.exists_homeomorph_extend`: a homeomorphism of a closed part of a space
  which fixes the points outside a subset that is open in the space extends by the identity.
* `Manifold3.GluePieces.nonempty_homeomorph_quot_of_homeomorph`: if a homeomorphism of `Q`
  carries `e (h x)` to `e (h' x)`, the gluings after `h` and after `h'` are homeomorphic.
* `Manifold3.GluePieces.nonempty_homeomorph_quot_of_isotopy`: the same conclusion from a collar
  of the surface in `Q` and an isotopy from the change of twist to the identity.
* `Manifold3.GluePieces.collar_upper`: the collar of the slice in the upper half of `S × ℝ`.
* `Manifold3.GluePieces.not_isPreconnected_connectedComponent_diff`: a closed set which lies in
  the closure of both of its open sides separates every component that it meets.
-/

open Set Topology Function

namespace Manifold3.GluePieces

section Extend

variable {K Q : Type*} [TopologicalSpace K] [TopologicalSpace Q]

open Classical in
/-- A homeomorphism `Θ` of a space `K`, which is embedded in `Q` as a closed subset by `κ`,
extends to a homeomorphism of `Q` that fixes every point outside `κ(K)`, provided that `Θ` fixes
every point outside a subset `V` of `K` whose image is open in `Q`. -/
theorem exists_homeomorph_extend_fixing {κ : K → Q} (hκ : IsClosedEmbedding κ) {V : Set K}
    (hV : IsOpen (κ '' V)) (Θ : K ≃ₜ K) (hΘ : ∀ z, z ∉ V → Θ z = z) :
    ∃ T : Q ≃ₜ Q, (∀ z, T (κ z) = κ (Θ z)) ∧ ∀ q, q ∉ range κ → T q = q := by
  let ext : (K ≃ₜ K) → Q → Q := fun Φ q => if h : q ∈ range κ then κ (Φ h.choose) else q
  have hext : ∀ (Φ : K ≃ₜ K) (z : K), ext Φ (κ z) = κ (Φ z) := by
    intro Φ z
    have h : κ z ∈ range κ := mem_range_self z
    have h1 : ext Φ (κ z) = κ (Φ h.choose) := dif_pos h
    rw [h1, hκ.injective h.choose_spec]
  have hext' : ∀ (Φ : K ≃ₜ K) (q : Q), q ∉ range κ → ext Φ q = q := fun Φ q hq => dif_neg hq
  have hcont : ∀ Φ : K ≃ₜ K, (∀ z, z ∉ V → Φ z = z) → Continuous (ext Φ) := by
    intro Φ hΦ
    have hcover : range κ ∪ (κ '' V)ᶜ = univ := by
      refine eq_univ_of_forall fun q => ?_
      by_cases hq : q ∈ range κ
      · exact Or.inl hq
      · exact Or.inr fun hq' => hq (image_subset_range κ V hq')
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hκ.isClosed_range hV.isClosed_compl
    · rw [continuousOn_iff_continuous_domRestrict]
      let φ := hκ.isEmbedding.toHomeomorph
      have h1 : (range κ).domRestrict (ext Φ) = (κ ∘ Φ) ∘ φ.symm := by
        funext y
        have h2 : κ (φ.symm y) = y := congrArg Subtype.val (φ.apply_symm_apply y)
        change ext Φ (y : Q) = κ (Φ (φ.symm y))
        rw [← hext Φ (φ.symm y), h2]
      rw [h1]
      exact (hκ.continuous.comp Φ.continuous).comp φ.symm.continuous
    · refine continuousOn_id.congr fun q hq => ?_
      by_cases h : q ∈ range κ
      · obtain ⟨z, rfl⟩ := h
        have hz : z ∉ V := fun hz => hq ⟨z, hz, rfl⟩
        rw [hext, hΦ z hz]
        rfl
      · exact hext' Φ q h
  have hinv : ∀ Φ : K ≃ₜ K, ∀ q, ext Φ.symm (ext Φ q) = q := by
    intro Φ q
    by_cases h : q ∈ range κ
    · obtain ⟨z, rfl⟩ := h
      rw [hext, hext, Φ.symm_apply_apply]
    · rw [hext' Φ q h, hext' Φ.symm q h]
  have hΘ' : ∀ z, z ∉ V → Θ.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hΘ z hz]
  exact ⟨{ toFun := ext Θ
           invFun := ext Θ.symm
           left_inv := hinv Θ
           right_inv := fun q => by simpa using hinv Θ.symm q
           continuous_toFun := hcont Θ hΘ
           continuous_invFun := hcont Θ.symm hΘ' }, hext Θ, hext' Θ⟩

/-- A homeomorphism of a closed part of a space that fixes the points outside a subset open in
the space extends to the space. -/
theorem exists_homeomorph_extend {κ : K → Q} (hκ : IsClosedEmbedding κ) {V : Set K}
    (hV : IsOpen (κ '' V)) (Θ : K ≃ₜ K) (hΘ : ∀ z, z ∉ V → Θ z = z) :
    ∃ T : Q ≃ₜ Q, ∀ z, T (κ z) = κ (Θ z) :=
  let ⟨T, hT, _⟩ := exists_homeomorph_extend_fixing hκ hV Θ hΘ
  ⟨T, hT⟩

end Extend

variable {S M : Type*} {e : S → M} {h h' : S → S} {P Q : Set M}
  {r r' : P ⊕ Q → P ⊕ Q → Prop}

section Topological

variable [TopologicalSpace M]

/-- If a homeomorphism `T` of the second piece carries the point `e (h x)` to the point
`e (h' x)`, for every point `x` of the surface, then gluing the pieces after the twist `h` and
gluing them after the twist `h'` give homeomorphic spaces: the first piece is kept and the second
piece is moved by `T`. -/
theorem nonempty_homeomorph_quot_of_homeomorph
    (hr : ∀ a b, r a b ↔ ∃ (p : P) (q : Q) (x : S), a = Sum.inl p ∧ b = Sum.inr q ∧
      (p : M) = e x ∧ (q : M) = e (h x))
    (hr' : ∀ a b, r' a b ↔ ∃ (p : P) (q : Q) (x : S), a = Sum.inl p ∧ b = Sum.inr q ∧
      (p : M) = e x ∧ (q : M) = e (h' x))
    (heQ : range e ⊆ Q) (T : Q ≃ₜ Q)
    (hT : ∀ (q : Q) (x : S), (q : M) = e (h x) → (T q : M) = e (h' x)) :
    Nonempty (Quot r ≃ₜ Quot r') := by
  have hf : ∀ a b, r a b → Quot.mk r' (Sum.map id T a) = Quot.mk r' (Sum.map id T b) := by
    intro a b hab
    obtain ⟨p, q, x, rfl, rfl, hp, hq⟩ := (hr a b).1 hab
    exact Quot.sound ((hr' _ _).2 ⟨p, T q, x, rfl, rfl, hp, hT q x hq⟩)
  have hg : ∀ a b, r' a b →
      Quot.mk r (Sum.map id T.symm a) = Quot.mk r (Sum.map id T.symm b) := by
    intro a b hab
    obtain ⟨p, q, x, rfl, rfl, hp, hq⟩ := (hr' a b).1 hab
    refine Quot.sound ((hr _ _).2 ⟨p, T.symm q, x, rfl, rfl, hp, ?_⟩)
    have h1 : T ⟨e (h x), heQ (mem_range_self _)⟩ = q :=
      Subtype.ext ((hT ⟨e (h x), heQ (mem_range_self _)⟩ x rfl).trans hq.symm)
    rw [← h1, Homeomorph.symm_apply_apply]
  exact ⟨{
    toFun := Quot.lift (fun a => Quot.mk r' (Sum.map id T a)) hf
    invFun := Quot.lift (fun a => Quot.mk r (Sum.map id T.symm a)) hg
    left_inv := fun c => Quot.inductionOn c fun a => by rcases a with p | q <;> simp
    right_inv := fun c => Quot.inductionOn c fun a => by rcases a with p | q <;> simp
    continuous_toFun := continuous_quot_lift _
      (continuous_quot_mk.comp (continuous_id.sumMap T.continuous))
    continuous_invFun := continuous_quot_lift _
      (continuous_quot_mk.comp (continuous_id.sumMap T.symm.continuous)) }⟩

variable [TopologicalSpace S] [CompactSpace S] [T2Space S] [T2Space M]

/-- Twists which differ by an isotopy give homeomorphic gluings, if the surface has a collar in
the second piece.  The collar is a continuous injective map `κ` of `S × [0, 1]` into `Q` with
`κ (x, 0) = e x`, whose part below height one is open in `Q`; the isotopy is a family `F t` of
homeomorphisms of `S`, continuous in time and point together, with `F 0 ∘ h = h'` and `F 1` the
identity.  The homeomorphism keeps the first piece and turns the slice of the collar at height
`t` by `F t`. -/
theorem nonempty_homeomorph_quot_of_isotopy
    (hr : ∀ a b, r a b ↔ ∃ (p : P) (q : Q) (x : S), a = Sum.inl p ∧ b = Sum.inr q ∧
      (p : M) = e x ∧ (q : M) = e (h x))
    (hr' : ∀ a b, r' a b ↔ ∃ (p : P) (q : Q) (x : S), a = Sum.inl p ∧ b = Sum.inr q ∧
      (p : M) = e x ∧ (q : M) = e (h' x))
    (κ : S × unitInterval → M) (hκc : Continuous κ) (hκi : Injective κ) (hκQ : range κ ⊆ Q)
    (hκ0 : ∀ x, κ (x, 0) = e x)
    (hκo : ∃ U : Set M, IsOpen U ∧ U ∩ Q = κ '' {z | z.2 < 1})
    (F : ℝ → S ≃ₜ S) (hFc : Continuous fun p : ℝ × S => F p.1 p.2)
    (hF0 : ∀ x, F 0 (h x) = h' x) (hF1 : ∀ x, F 1 x = x) :
    Nonempty (Quot r ≃ₜ Quot r') := by
  -- the collar as a closed embedding into the piece
  let κQ : S × unitInterval → Q := fun z => ⟨κ z, hκQ (mem_range_self z)⟩
  have hκQc : Continuous κQ := hκc.subtype_mk _
  have hκQi : Injective κQ := fun z z' hz => hκi (congrArg Subtype.val hz)
  have hκQe : IsClosedEmbedding κQ := hκQc.isClosedEmbedding hκQi
  -- its part below height one is open in the piece
  have hV : IsOpen (κQ '' {z : S × unitInterval | z.2 < 1}) := by
    obtain ⟨U, hU, hUQ⟩ := hκo
    have h1 : κQ '' {z : S × unitInterval | z.2 < 1} = Subtype.val ⁻¹' U := by
      ext q
      constructor
      · rintro ⟨z, hz, rfl⟩
        have h2 : κ z ∈ U ∩ Q := hUQ ▸ mem_image_of_mem κ hz
        exact h2.1
      · intro hq
        have h2 : (q : M) ∈ κ '' {z : S × unitInterval | z.2 < 1} := hUQ ▸ ⟨hq, q.2⟩
        obtain ⟨z, hz, hzq⟩ := h2
        exact ⟨z, hz, Subtype.ext hzq⟩
    rw [h1]
    exact hU.preimage continuous_subtype_val
  -- the isotopy as a homeomorphism of the collar
  let Θe : S × unitInterval ≃ S × unitInterval :=
    { toFun := fun z => (F z.2 z.1, z.2)
      invFun := fun z => ((F z.2).symm z.1, z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  have hΘc : Continuous Θe :=
    (hFc.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).prodMk
      continuous_snd
  let Θ : S × unitInterval ≃ₜ S × unitInterval := hΘc.homeoOfEquivCompactToT2
  have hΘ : ∀ z : S × unitInterval, z ∉ {z : S × unitInterval | z.2 < 1} → Θ z = z := by
    intro z hz
    have h1 : z.2 = 1 := le_antisymm unitInterval.le_one' (not_lt.1 hz)
    change (F z.2 z.1, z.2) = z
    rw [h1]
    exact Prod.ext (by simpa using hF1 z.1) h1.symm
  obtain ⟨T, hT⟩ := exists_homeomorph_extend hκQe hV Θ hΘ
  have heQ : range e ⊆ Q := by
    rintro _ ⟨x, rfl⟩
    rw [← hκ0 x]
    exact hκQ (mem_range_self _)
  refine nonempty_homeomorph_quot_of_homeomorph hr hr' heQ T fun q x hq => ?_
  have h1 : q = κQ (h x, 0) := Subtype.ext (hq.trans (hκ0 (h x)).symm)
  rw [h1, hT]
  change κ (F (0 : unitInterval) (h x), 0) = e (h' x)
  rw [← hκ0 (h' x), ← hF0 x]
  simp

end Topological

/-- The slice at height zero of the product `S × ℝ` has a collar in the upper half: the map
`(x, t) ↦ (x, t)` of `S × [0, 1]` is continuous and injective, it takes its values in the upper
half, and the image of the part below height one is the part of the upper half below height
one. -/
theorem collar_upper [TopologicalSpace S] :
    Continuous (fun z : S × unitInterval => ((z.1, (z.2 : ℝ)) : S × ℝ)) ∧
      Injective (fun z : S × unitInterval => ((z.1, (z.2 : ℝ)) : S × ℝ)) ∧
      range (fun z : S × unitInterval => ((z.1, (z.2 : ℝ)) : S × ℝ)) ⊆ {p : S × ℝ | 0 ≤ p.2} ∧
      {p : S × ℝ | p.2 < 1} ∩ {p : S × ℝ | 0 ≤ p.2} =
        (fun z : S × unitInterval => ((z.1, (z.2 : ℝ)) : S × ℝ)) '' {z | z.2 < 1} := by
  refine ⟨continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd), ?_, ?_, ?_⟩
  · intro z z' hz
    have hz' : ((z.1, (z.2 : ℝ)) : S × ℝ) = (z'.1, (z'.2 : ℝ)) := hz
    exact Prod.ext (Prod.mk.inj hz').1 (Subtype.ext (Prod.mk.inj hz').2)
  · rintro _ ⟨z, rfl⟩
    exact z.2.2.1
  · ext p
    constructor
    · rintro ⟨hp1, hp0⟩
      have hp1' : p.2 < 1 := hp1
      have hp0' : 0 ≤ p.2 := hp0
      exact ⟨(p.1, ⟨p.2, hp0', hp1'.le⟩), hp1', rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, z.2.2.1⟩

/-- A closed set `F` which lies in the closure of each of two disjoint open sets covering its
complement separates every component of the space that it meets, if the components are open: the
complement of `F` in the component of a point of `F` is not connected. -/
theorem not_isPreconnected_connectedComponent_diff [TopologicalSpace M]
    [LocallyConnectedSpace M] {F U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hcov : Fᶜ ⊆ U ∪ V) (hFU : F ⊆ closure U) (hFV : F ⊆ closure V)
    (hFU' : Disjoint F U) (hFV' : Disjoint F V) {m : M} (hm : m ∈ F) :
    ¬ IsPreconnected (connectedComponent m \ F) := by
  intro hconn
  have hC : IsOpen (connectedComponent m) := isOpen_connectedComponent
  obtain ⟨u, huC, huU⟩ : (connectedComponent m ∩ U).Nonempty :=
    mem_closure_iff.1 (hFU hm) _ hC mem_connectedComponent
  obtain ⟨v, hvC, hvV⟩ : (connectedComponent m ∩ V).Nonempty :=
    mem_closure_iff.1 (hFV hm) _ hC mem_connectedComponent
  have huF : u ∉ F := fun hu => hFU'.le_bot ⟨hu, huU⟩
  have hvF : v ∉ F := fun hv => hFV'.le_bot ⟨hv, hvV⟩
  obtain ⟨w, -, hwU, hwV⟩ := hconn U V hU hV (fun w hw => hcov hw.2)
    ⟨u, ⟨huC, huF⟩, huU⟩ ⟨v, ⟨hvC, hvF⟩, hvV⟩
  exact hUV.le_bot ⟨hwU, hwV⟩

end Manifold3.GluePieces

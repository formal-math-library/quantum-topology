import Canon.Lemmas.Supergeometry.Line.FermionFock
import Canon.Lemmas.Supergeometry.LocalSystem

/-!
# Moving frames

There are enough frames that move continuously with the parameters: one in every component, and
images and preimages under maps of bordisms, near every parameter.

## Main results

* `Supermanifold.LineBordism.MovingFrame.exists_piece_eq`,
  `Supermanifold.LineBordism.MovingFrame.exists_image`,
  `Supermanifold.LineBordism.Map.IsFibrewise.exists_forall₂_isImage`.
-/

open TopologicalSpace Set Filter Topology FurtherTheory

noncomputable section

namespace Supermanifold

open LineFamily

variable {S' S : Supermanifold.{0}}

section Section

variable {X' X S : Type*} [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace S]
  {p : X → S}

/-- The map `p` has a section, defined and continuous near the image of `x`, through `x`. -/
def HasSection (p : X → S) (x : X) : Prop :=
  ∃ σ : S → X, σ (p x) = x ∧ ∀ᶠ s in 𝓝 (p x), ContinuousAt σ s ∧ p (σ s) = s

theorem HasSection.of_comp {k : X' → X} {x : X'} (h : HasSection (p ∘ k) x) (hk : Continuous k) :
    HasSection p (k x) := by
  obtain ⟨σ, hσ, h⟩ := h
  exact ⟨k ∘ σ, congrArg k hσ, h.mono fun s hs => ⟨hk.continuousAt.comp hs.1, hs.2⟩⟩

theorem HasSection.comp {q : X' → X} {x : X'} (h : HasSection p (q x)) (hq : IsLocalHomeomorph q) :
    HasSection (p ∘ q) x := by
  obtain ⟨φ, hx, rfl⟩ := hq x
  obtain ⟨σ, hσ, h⟩ := h
  refine ⟨φ.symm ∘ σ, (congrArg φ.symm hσ).trans (φ.left_inv hx), ?_⟩
  filter_upwards [h, h.self_of_nhds.1.preimage_mem_nhds
    (φ.open_target.mem_nhds (hσ.symm ▸ φ.map_source hx))] with s hs hs'
  exact ⟨(φ.continuousAt_symm hs').comp hs.1, (congrArg p (φ.right_inv hs')).trans hs.2⟩

theorem _root_.IsLocalHomeomorph.hasSection (h : IsLocalHomeomorph p) (x : X) : HasSection p x :=
  HasSection.comp (p := id) ⟨id, rfl, .of_forall fun _ => ⟨continuousAt_id, rfl⟩⟩ h

end Section

theorem LineFamily.hasSection_proj (Y : LineFamily S) (y : Y.total.space) :
    HasSection Y.proj y := by
  obtain ⟨c, hc, hy⟩ := Y.exists_chart y
  have h : HasSection Prod.fst (c.position Y.proj ⟨y, hy⟩) :=
    ⟨fun s => (s, _), rfl, .of_forall fun s => ⟨by fun_prop, rfl⟩⟩
  exact (h.comp (Y.isOpenEmbedding c hc).1.isLocalHomeomorph).of_comp (k := Subtype.val)
    continuous_subtype_val

namespace LineBordism

variable {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} {k : ℕ} {U : Opens S.space}

theorem hasSection_core (x : B.core) : HasSection (fun x : B.core => B.family.proj x.1) x := by
  have key (Y : LineObject S) {φ : LocalHom Y.total B.family.total}
      (hφ : LineFamily.IsIsometry (.id S) Y.toLineFamily B.family φ)
      (h : range Y.incl ⊆ φ.domain) (h' : φ.image (range Y.incl) ⊆ B.core)
      (hx : x.1 ∈ φ.image (range Y.incl)) :
      HasSection (fun x : B.core => B.family.proj x.1) x := by
    obtain ⟨_, _⟩ := x
    obtain ⟨⟨_, _⟩, ⟨y, rfl⟩, rfl⟩ := hx
    have e : (fun x : B.core => B.family.proj x.1) ∘ (fun y => ⟨φ.map ⟨Y.incl y, h ⟨y, rfl⟩⟩,
        h' ⟨_, ⟨y, rfl⟩, rfl⟩⟩) = Y.proj.comp Y.incl := funext fun y => hφ.proj_apply _
    exact HasSection.of_comp (x := y) (e ▸ Y.isLocalHomeomorph_core.hasSection y)
      ((φ.map.comp (Y.incl.lift fun y => h ⟨y, rfl⟩)).toContinuousMap.continuous.subtype_mk _)
  by_cases h₀ : x.1 ∈ B.source.image (range Y₀.incl)
  · exact key Y₀ B.isIsometry_source B.core_subset_source B.image_source_core_subset h₀
  by_cases h₁ : x.1 ∈ B.target.image (range Y₁.incl)
  · exact key Y₁ B.isIsometry_target B.core_subset_target B.image_target_core_subset h₁
  let i (x : interior B.core) : B.core := ⟨x.1, interior_subset x.2⟩
  let x' : interior B.core := ⟨x.1, mem_interior_core x.2 h₀ h₁⟩
  have h : HasSection ((fun x : B.core => B.family.proj x.1) ∘ i) x' :=
    (B.family.hasSection_proj x'.1).comp
      isOpen_interior.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  exact h.of_comp (by fun_prop)

/-- Points of the spin double cover that move continuously are near every parameter those of moving
frames. -/
theorem MovingFrame.exists_toSpin_eq (i : Fin k) {σ : U → B.family.Spin B.core} (hσ : Continuous σ)
    (hp : ∀ s, B.family.proj (σ s).point = s.1) (s : U) : ∃ (N : Opens S.space) (hN : N ≤ U)
      (p : B.MovingFrame k N), s.1 ∈ N ∧ p.1 = i ∧
        ∀ t, (p.2.1 t).toSpin = σ (Set.inclusion hN t) := by
  have hc := (σ s).exists_chart
  obtain ⟨c, hc⟩ := hc
  have h : IsOpen {t : U | (σ t).point.1 ∈ c.1.domain} :=
    c.1.domain.2.preimage (continuous_subtype_val.comp (Spin.continuous_point.comp hσ))
  obtain ⟨V, hV, e⟩ := h
  have hN : U ⊓ ⟨V, hV⟩ ≤ U := inf_le_left
  have h (t : (U ⊓ ⟨V, hV⟩ : Opens S.space)) : (σ (Set.inclusion hN t)).point.1 ∈ c.1.domain :=
    (Set.ext_iff.1 e (Set.inclusion hN t)).1 t.2.2
  have h' : Continuous fun t => (⟨σ (Set.inclusion hN t), h t⟩ :
      {b : B.family.Spin B.core // b.point.1 ∈ c.1.domain}) :=
    (hσ.comp (continuous_inclusion hN)).subtype_mk _
  exact ⟨_, hN, (i, ⟨⟨_, (Frame.continuous_ofSpin c).comp h'⟩, fun t => hp _⟩),
    ⟨s.2, e.superset hc⟩, rfl, fun t => Frame.toSpin_ofSpin _ _ _⟩

namespace MovingFrame

variable {S' : Supermanifold.{0}} {f : Hom S' S} {Y₀' Y₁' : LineObject S'}
  {B' : LineBordism Y₀' Y₁'} {φ : Germ B'.core B.core} {n : ℤ}

theorem isImage_iff (hφ : IsIsometricGerm f B'.family B.family φ) {U' : Opens S'.space}
    {p' : B'.MovingFrame k U'} {p : B.MovingFrame k U} : IsImage f φ p' p ↔ p'.1 = p.1 ∧
      ∀ t s, f t.1 = s.1 → Spin.map hφ (p'.2.1 t).toSpin = (p.2.1 s).toSpin := by
  simp only [IsImage, Frame.isImage_iff hφ]

theorem IsImage.restrict {U' V' : Opens S'.space} {p' : B'.MovingFrame k V'} {p : B.MovingFrame k U}
    (h : IsImage f φ p' p) (hV : U' ≤ V') : IsImage f φ (p'.restrict hV) p :=
  ⟨h.1, fun t s e => h.2 (Set.inclusion hV t) s e⟩

/-- Near every parameter a moving frame has an image. -/
theorem exists_image {Z₀ Z₁ : LineObject S} {C : LineBordism Z₀ Z₁} {φ : Germ C.core B.core}
    (hφ : IsIsometricGerm (.id S) C.family B.family φ) (p : C.MovingFrame k U) (s : U) :
    ∃ (N : Opens S.space) (hN : N ≤ U) (q : B.MovingFrame k N), s.1 ∈ N ∧
      IsImage (.id S) φ (p.restrict hN) q := by
  have h := exists_toSpin_eq p.1 (σ := fun t => Spin.map hφ (p.2.1 t).toSpin)
    ((Spin.continuous_map hφ).comp (Frame.continuous_toSpin.comp p.2.1.continuous))
    (fun t => (hφ.proj_toFun _).trans (Frame.proj_toSpin (p.2.2 t))) s
  obtain ⟨N, hN, q, hs, hi, hq⟩ := h
  refine ⟨N, hN, q, hs, (isImage_iff hφ).2 ⟨hi.symm, fun t t' e => ?_⟩⟩
  obtain rfl : t = t' := Subtype.ext e
  exact (hq t).symm

/-- In every component there is a moving frame. -/
theorem exists_piece_eq {s : S.space} (x : B.Pieces n s) : ∃ (N : Opens S.space) (hs : s ∈ N)
    (p : B.MovingFrame n.natAbs N), p.piece ⟨s, hs⟩ = x := by
  obtain ⟨i, x⟩ := x
  obtain ⟨b, rfl, rfl⟩ := exists_fibreComponent_eq (x : B.family.SpinComponents B.core s)
  have h := (hasSection_core b.point).comp Spin.isCoveringMap_point.isLocalHomeomorph
  obtain ⟨σ, hσ, h⟩ := h
  have h' := exists_opens h
  obtain ⟨U, hs, h⟩ := h'
  have h' := exists_toSpin_eq i (U := U) (σ := fun s => σ s) (continuous_iff_continuousAt.2 fun s =>
    (h s s.2).1.comp continuousAt_subtype_val) (fun s => (h s s.2).2) ⟨_, hs⟩
  obtain ⟨N, hN, p, hs, rfl, hp⟩ := h'
  refine ⟨N, hs, p, congrArg (Sigma.mk p.1) (congrArg ConnectedComponents.mk (Subtype.ext ?_))⟩
  exact (hp _).trans hσ

end MovingFrame

section Lift

variable {f : Hom S' S} {Y₀' Y₁' : LineObject S'} {B' : LineBordism Y₀' Y₁'} {φ : Map f B' B}

theorem Map.IsFibrewise.isInducing_spin (h : φ.IsFibrewise) :
    IsInducing fun a : B'.family.Spin B'.core =>
      (B'.family.proj a.point, Spin.map φ.isIsometric a) := by
  have hc := Spin.isProperMap_proj B'.isProperMap_core
  have h₁ : Continuous fun a : B'.family.Spin B'.core =>
      (B'.family.proj a.point, Spin.map φ.isIsometric a) :=
    hc.continuous.prodMk (Spin.continuous_map φ.isIsometric)
  refine (IsClosedEmbedding.of_continuous_injective_isClosedMap h₁ (fun a b e => ?_)
    (isProperMap_of_comp_of_t2 h₁ continuous_fst hc).isClosedMap).isInducing
  have e' : Spin.map φ.isIsometric a = Spin.map φ.isIsometric b := congrArg Prod.snd e
  refine (Spin.point_eq_iff.1 ((h.2.2 _).injOn (congrArg Prod.fst e) rfl
    (congrArg Spin.point e'))).resolve_right ?_
  rintro rfl
  exact Spin.neg_ne_self _ ((Spin.map_neg _ b).symm.trans e')

/-- Near every parameter a moving frame can be pulled back along a map of bordisms. -/
theorem Map.IsFibrewise.exists_isImage (h : φ.IsFibrewise) (p : B.MovingFrame k U) {t : S'.space}
    (ht : f t ∈ U) : ∃ (N : Opens S'.space) (_ : N ≤ Opens.comap f.toContinuousMap U)
      (q : B'.MovingFrame k N), t ∈ N ∧ MovingFrame.IsImage f φ.onFamily q p := by
  have key (t : Opens.comap f.toContinuousMap U) : ∃ a : B'.family.Spin B'.core,
      B'.family.proj a.point = t.1 ∧
        Spin.map φ.isIsometric a = (p.2.1 ⟨f t.1, t.2⟩).toSpin := by
    obtain ⟨y, hy, e⟩ := (h.2.2 t.1).surjOn (Frame.proj_toSpin (p.2.2 ⟨f t.1, t.2⟩))
    obtain ⟨a, rfl, ha⟩ := Spin.exists_map_eq φ.isIsometric e.symm
    exact ⟨a, hy, ha⟩
  choose σ hσ hσ' using key
  have hσc : Continuous σ := h.isInducing_spin.continuous_iff.2 <| .prodMk
    (continuous_subtype_val.congr fun t => (hσ t).symm)
    ((Frame.continuous_toSpin.comp (p.2.1.continuous.comp ((f.toContinuousMap.continuous.comp
      continuous_subtype_val).subtype_mk _))).congr fun t => (hσ' t).symm)
  have h := MovingFrame.exists_toSpin_eq p.1 hσc hσ ⟨t, ht⟩
  obtain ⟨N, hN, q, hs, hi, hq⟩ := h
  refine ⟨N, hN, q, hs, (MovingFrame.isImage_iff φ.isIsometric).2 ⟨hi, fun t s e => ?_⟩⟩
  obtain rfl : s = ⟨f t.1, hN t.2⟩ := Subtype.ext e.symm
  exact (congrArg _ (hq t)).trans (hσ' _)

theorem Map.IsFibrewise.exists_forall₂_isImage (h : φ.IsFibrewise) (L : List (B.MovingFrame k U))
    {t : S'.space} (ht : f t ∈ U) : ∃ (N : Opens S'.space) (_ : N ≤ Opens.comap f.toContinuousMap U)
      (L' : List (B'.MovingFrame k N)), t ∈ N ∧
        List.Forall₂ (MovingFrame.IsImage f φ.onFamily) L' L := by
  induction L with
  | nil => exact ⟨_, le_rfl, [], ht, .nil⟩
  | cons p L ih =>
    obtain ⟨N₁, hN₁, q, h₁, hq⟩ := h.exists_isImage p ht
    obtain ⟨N₂, hN₂, L', h₂, hL⟩ := ih
    exact ⟨N₁ ⊓ N₂, inf_le_left.trans hN₁,
      q.restrict inf_le_left :: L'.map (.restrict inf_le_right), ⟨h₁, h₂⟩, .cons (hq.restrict _)
        (List.forall₂_map_left_iff.2 (hL.imp fun _ _ h => h.restrict _))⟩

end Lift

end LineBordism

end Supermanifold

end

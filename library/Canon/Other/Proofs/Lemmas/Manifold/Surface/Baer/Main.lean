import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.SmallGroups
import Canon.Other.Proofs.Lemmas.Knot.Exterior.CircleMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.CoreImage
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.CoreRotation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Lines
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.StandardNecklace
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.SurfaceTypeGroup
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Twist
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# Baer's theorem on the standard surface

A diffeomorphism of the standard surface of positive genus which acts on the fundamental group as
an inner automorphism is smoothly isotopic to the identity: its equivariant lift to the universal
covering is made the identity over one circle of a necklace after the other.

## Main results

* `Canon.Baer.isSmoothlyIsotopicToId_of_inner`: Baer's theorem.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → F} {n : ℕ}

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- Where the loops at a point commute, every deck transformation is central. -/
theorem isEquivariantLift_deck (hp : IsCoveringMap p) {e₀ : E}
    (hcomm : ∀ a b : FundamentalGroup F (p e₀), a * b = b * a) {δ : E → E} (hδ : Continuous δ)
    (hpδ : ∀ z, p (δ z) = p z) : IsEquivariantLift p id δ := by
  obtain ⟨c⟩ := PathConnectedSpace.joined e₀ (δ e₀)
  set γ : Path (p e₀) (p e₀) := (c.map hp.continuous).cast rfl (hpδ e₀).symm
  obtain ⟨G, hG, hG0⟩ := exists_isEquivariantLift hp (f := ContinuousMap.id F) γ fun a => by
    have h := hcomm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def] at h
    simp only [← Path.Homotopic.Quotient.mk_trans] at h
    rw [show a.map (ContinuousMap.id F).continuous = a from Path.map_id a]
    exact (Path.Homotopic.Quotient.exact h).symm
  have hl := (hp.eq_liftPath_iff' (Γ := (c : C(unitInterval, E))) γ.source).2 ⟨rfl, c.source⟩
  have h0 : G e₀ = δ e₀ :=
    hG0.trans ((congrArg (fun l : C(unitInterval, E) => l 1) hl).symm.trans c.target)
  obtain rfl : G = δ := hp.eq_of_comp_eq hG.continuous hδ
    (funext fun z => (hG.proj_apply z).trans (hpδ z).symm) e₀ h0
  exact hG

namespace Necklace

/-- When the lift of a map is the identity over some circles, the map is changed by an isotopy so
that the lift is the identity over one more circle as well. For the first circle one needs that
lines over it are carried to themselves or that decks are central. -/
theorem exists_fix_insert (N : Necklace F n) (o : ManifoldOrientation (𝓡 2) F)
    (hp : IsCoveringMap p) (hsurj : Surjective p) (i : ZMod n)
    {J : Set (ZMod n)} (hi : i ∉ J) (hJ : i - 1 ∈ J ∨ J = ∅ ∧
      (6 ≤ n ∨ ∀ δ : E → E, Continuous δ → (∀ z, p (δ z) = p z) → IsEquivariantLift p id δ))
    (f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) {F' : E → E} (hF : IsEquivariantLift p f F')
    (hfix : ∀ j ∈ J, ∀ z, p z ∈ N.core j → F' z = z) :
    ∃ (h : F → F) (G : E → E), IsSmoothlyIsotopicToId (𝓡 2) ∅ h ∧
      IsEquivariantLift p (h ∘ f) G ∧ ∀ j, j = i ∨ j ∈ J → ∀ z, p z ∈ N.core j → G z = z := by
  set P : Set F := ⋃ j ∈ J, N.core j with hPdef
  have hfP : ∀ x ∈ P, f x = x := fun x hx => by
    obtain ⟨z, rfl⟩ := hsurj x
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
    rw [← hF.proj_apply, hfix j hj z hxj]
  -- the circle is carried to itself
  obtain ⟨h₁, hh₁, hcore⟩ := N.exists_image_core_eq o hp hsurj f hF i J hi
    (fun j hj => (image_congr fun x hx => hfP x (mem_biUnion hj hx)).trans (image_id _))
    (fun j hj _ z hz => hfix j hj z hz)
  obtain ⟨φ, rfl⟩ := hh₁.exists_diffeomorph
  obtain ⟨K₁, hK₁, hK₁P⟩ := exists_isEquivariantLift_of_isotopic hp hh₁
  set F₁ := K₁ ∘ F' with hF₁def
  have hF₁ : IsEquivariantLift p (f.trans φ) F₁ := hK₁.comp hF
  have hF₁P : ∀ z, p z ∈ P → F₁ z = z := fun z hz => by
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz
    show K₁ (F' z) = z
    rw [hfix j hj z hzj, hK₁P z hz]
  obtain ⟨C, d, hC, hpC, hd, hpd, hdC⟩ := N.exists_line hp hsurj i
  have hinj : Injective C := injective_line (hp := hp) hpC hC
  have hcore' : f.trans φ '' N.core i = N.core i := hcore
  obtain ⟨δ, hδe, hδP, y, hy⟩ : ∃ δ : E → E, IsEquivariantLift p id δ ∧
      (∀ z, p z ∈ P → δ z = z) ∧ ∃ y, δ (F₁ (C 0)) = C y := by
    have hid : IsEquivariantLift p id id := ⟨continuous_id, fun _ => rfl, fun _ _ _ _ => rfl⟩
    by_cases h1 : i - 1 ∈ J
    · refine ⟨id, hid, fun _ _ => rfl, 0, hF₁P _ (mem_biUnion h1 ?_)⟩
      rw [hpC]
      exact N.mem_band_iff.2 (.inr (.inl ⟨⟨0, Int.cast_zero.symm⟩, rfl⟩))
    obtain ⟨rfl, hn | hc⟩ := hJ.resolve_left h1
    · have hmem : ∀ x, p (F₁ (C x)) ∈ N.core i := fun x => by
        rw [hF₁.proj_apply, hpC]
        exact hcore'.le ⟨_, ⟨x, rfl⟩, rfl⟩
      have hr := range_eq_of_mem_core (by omega) hp hC hpC hd hpd hdC
        (hF₁.continuous.comp hC) hmem fun x => by
          show F₁ (C (x + 1)) = d (F₁ (C x))
          rw [hdC, hF₁.comm d hd hpd]
      obtain ⟨y, hy⟩ := hr.le ⟨0, rfl⟩
      exact ⟨id, hid, fun _ _ => rfl, y, hy.symm⟩
    -- with central decks any deck may be put in
    obtain ⟨u, hu⟩ := hcore'.le ⟨_, ⟨0, rfl⟩, rfl⟩
    obtain ⟨δ, hδ, hpδ, hδy⟩ := exists_deck hp (x := F₁ (C 0)) (y := C u) (by
      rw [hF₁.proj_apply, hpC, hpC]; exact hu.symm)
    exact ⟨δ, hc δ hδ hpδ, fun z hz => absurd hz (by simp [hPdef]), u, hδy⟩
  have hG₁ : IsEquivariantLift p (f.trans φ) (δ ∘ F₁) := hδe.comp hF₁
  have hG₁P : ∀ z, p z ∈ P → (δ ∘ F₁) z = z := fun z hz => by
    show δ (F₁ z) = z
    rw [hF₁P z hz, hδP z hz]
  obtain ⟨h₂, K₂, hh₂, hK₂, hK₂P, hK₂i⟩ := N.exists_fix_core hp i (f.trans φ) hG₁ hcore' hC hpC
    hinj hd hpd hdC hy (P := P) fun x t hx => hG₁P _ (by
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      refine mem_biUnion hj ?_
      rw [hpC]
      rcases N.mem_band_iff.1 hxj with ⟨-, rfl⟩ | h
      exacts [absurd hj hi, N.mem_band_iff.2 (.inr h)])
  have hmono : ∀ {h : F → F}, IsSmoothlyIsotopicToId (𝓡 2) P h →
      IsSmoothlyIsotopicToId (𝓡 2) ∅ h := by
    rintro h ⟨H, G, a, b, c, e, -, h0, h1⟩
    exact ⟨H, G, a, b, c, e, fun _ _ hx => absurd hx (notMem_empty _), h0, h1⟩
  refine ⟨h₂ ∘ φ, K₂ ∘ δ ∘ F₁, (hmono hh₂).comp (hmono hh₁), hK₂.comp hG₁, ?_⟩
  rintro j (rfl | hj) z hz
  · exact hK₂i z hz
  · show K₂ ((δ ∘ F₁) z) = z
    rw [hG₁P z (mem_biUnion hj hz), hK₂P z (mem_biUnion hj hz)]

/-- A map with an equivariant lift is isotopic to the identity, unless the necklace has fewer than
six circles and the decks are not central. -/
theorem isSmoothlyIsotopicToId_of_isEquivariantLift (N : Necklace F n)
    (o : ManifoldOrientation (𝓡 2) F) (hp : IsCoveringMap p) (hsurj : Surjective p)
    (hn : 6 ≤ n ∨ ∀ δ : E → E, Continuous δ → (∀ z, p (δ z) = p z) → IsEquivariantLift p id δ)
    (f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) {F' : E → E} (hF : IsEquivariantLift p f F') :
    IsSmoothlyIsotopicToId (𝓡 2) ∅ f := by
  have hn4 := N.four_le
  have : NeZero n := ⟨by omega⟩
  have key : ∀ k ≤ n, ∃ (u : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (G : E → E),
      IsSmoothlyIsotopicToId (𝓡 2) ∅ u ∧ IsEquivariantLift p (f.trans u) G ∧
        ∀ j : ZMod n, j.val < k → ∀ z, p z ∈ N.core j → G z = z := by
    intro k hk
    induction k with
    | zero => exact ⟨.refl (𝓡 2) F ∞, F', .id ∅, hF, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨u, G, hu, hG, hfix⟩ := ih (by omega)
      have hval : (k : ZMod n).val = k := ZMod.val_cast_of_lt (by omega)
      obtain ⟨h, G', hh, hG', hfix'⟩ := N.exists_fix_insert o hp hsurj (k : ZMod n)
        (J := {j | j.val < k}) (by simp [hval]) (by
          rcases k with - | k
          · exact .inr ⟨by simp, hn⟩
          · refine .inl ?_
            show ((k + 1 : ℕ) - 1 : ZMod n).val < k + 1
            rw [Nat.cast_succ, add_sub_cancel_right, ZMod.val_cast_of_lt (by omega)]
            omega)
        (f.trans u) hG hfix
      obtain ⟨φ, rfl⟩ := hh.exists_diffeomorph
      refine ⟨u.trans φ, G', hh.comp hu, hG', fun j hj => hfix' j ?_⟩
      rcases (Nat.lt_succ_iff_lt_or_eq.1 hj).symm with h | h
      · exact .inl (by rw [← h, ZMod.natCast_zmod_val])
      · exact .inr h
  obtain ⟨u, G, hu, hG, hfix⟩ := key n le_rfl
  have hrest := N.isSmoothlyIsotopicToId_of_eq_id_on_graph (f.trans u) fun x hx => by
    obtain ⟨z, rfl⟩ := hsurj x
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    rw [← hG.proj_apply, hfix j (ZMod.val_lt j) z hj]
  have hinv := IsSmoothlyIsotopicToId.symm (f := u.toHomeomorph) hu
  have : ⇑f = u.toHomeomorph.symm ∘ f.trans u := funext fun x =>
    (u.symm_apply_apply (f x)).symm
  exact this ▸ hinv.comp hrest

end Necklace

namespace Baer

open HandlebodyProfile

/-- Baer's theorem: a diffeomorphism of the standard surface of positive genus that acts on the
fundamental group as an inner automorphism is smoothly isotopic to the identity. -/
theorem isSmoothlyIsotopicToId_of_inner {g : ℕ} (hg : 1 ≤ g) (f : Surface g ≃ₜ Surface g)
    (hf : f ∈ diffeomorphismGroup (𝓡 2) (Surface g)) {x : Surface g} (q : Path (f x) x)
    (h : ∀ a, FundamentalGroup.fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.map (f : C(Surface g, Surface g)) x a) = a) :
    IsSmoothlyIsotopicToId (𝓡 2) ∅ f := by
  obtain ⟨N⟩ := StandardSurface.exists_necklace hg
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (Surface g)
  obtain ⟨E, _, p, hp, hsurj, _, _⟩ := exists_simplyConnected_covering (X := Surface g) fun y => by
    obtain ⟨V, hV, hyV, hsc⟩ := exists_simplyConnected_nhds_of_chart
      (chartAt (EuclideanSpace ℝ (Fin 2)) y) isOpen_univ ⟨y, trivial⟩ (mem_chart_source _ y)
    refine ⟨Subtype.val '' V, (isOpen_univ.isOpenMap_subtype_val _ hV).mem_nhds
      ⟨_, hyV, rfl⟩, fun a l hl => ?_⟩
    have hl' : ∀ t, (⟨l t, trivial⟩ : (univ : Set (Surface g))) ∈ V := fun t => by
      obtain ⟨⟨z, hu⟩, hz, hzl⟩ := hl ⟨t, rfl⟩
      obtain rfl : z = l t := hzl
      exact hz
    have ha : (⟨a, trivial⟩ : (univ : Set (Surface g))) ∈ V := by simpa using hl' 0
    let l' : Path (⟨⟨a, trivial⟩, ha⟩ : V) ⟨⟨a, trivial⟩, ha⟩ :=
      { toFun := fun t => ⟨⟨l t, trivial⟩, hl' t⟩
        source' := Subtype.ext (Subtype.ext l.source)
        target' := Subtype.ext (Subtype.ext l.target) }
    exact (SimplyConnectedSpace.paths_homotopic l' (Path.refl _)).map
      ⟨fun z : V => (z.1.1 : Surface g), by fun_prop⟩
  obtain ⟨e₀, rfl⟩ := hsurj x
  obtain ⟨F', hF, -⟩ := exists_isEquivariantLift hp (f := (f : C(Surface g, Surface g))) q.symm
    fun a => by
      have h' := h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))
      change (Path.Homotopic.Quotient.mk q).symm.trans
        ((Path.Homotopic.Quotient.mk (a.map f.continuous)).trans (Path.Homotopic.Quotient.mk q)) =
          Path.Homotopic.Quotient.mk a at h'
      apply Path.Homotopic.Quotient.exact
      conv_rhs => rw [Path.Homotopic.Quotient.mk_trans, ← h']
      simp [Path.Homotopic.Quotient.trans_assoc]
  refine N.isSmoothlyIsotopicToId_of_isEquivariantLift (StandardCollar.orientation g) hp hsurj ?_
    ⟨f.toEquiv, hf.1, hf.2⟩ hF
  rcases Nat.lt_or_ge g 2 with h2 | h2
  · obtain rfl : g = 1 := by omega
    obtain ⟨e₁⟩ := QuantumRep.nonempty_mulEquiv_surfaceGroup (S := StandardCollar.surface 1)
      (StandardSurface.isSurfaceOfType 1) (p e₀)
    obtain ⟨e₂⟩ := CharacterVariety.nonempty_mulEquiv_orientableWord_one
    let e₀₁ : FundamentalGroup (Surface 1) (p e₀) ≃* Multiplicative (ℤ × ℤ) := e₁.trans e₂
    exact .inr fun δ => isEquivariantLift_deck hp fun a b => e₀₁.injective
      ((map_mul e₀₁ a b).trans ((mul_comm _ _).trans (map_mul e₀₁ b a).symm))
  · exact .inl (by omega)

end Baer

end Canon

end

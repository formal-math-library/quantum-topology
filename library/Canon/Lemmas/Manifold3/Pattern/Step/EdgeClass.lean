/-
The new faces of an edge of a tree of pieces as a class of forgotten planes.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileSimplyConnected
import Canon.Lemmas.Manifold3.Pattern.RealisationGroup

/-!
# The class of an edge

In a realisation of the child at a vertex, forget the planes of the new faces. Those of one edge
are a class of forgotten planes, with the stabiliser of the edge as its symmetries. The pattern of
the new faces of an edge is connected and simply connected and meets the kept faces in arcs, so
the filled domain of the class is simply connected.

## Main definitions

* `Manifold3.Pattern.TreeOfPieces.keptFaces`, `Manifold3.Pattern.TreeOfPieces.edgeFaces`: the
  faces kept and those of one edge.
* `Manifold3.Pattern.TreeOfPieces.edgeSymmetries`: the isometries of the edge.

## Main results

* `Manifold3.Pattern.TreeOfPieces.isForgottenClass_edgeFaces`: the class.
* `Manifold3.Pattern.TreeOfPieces.isSimplyConnected_filledDomain_edgeFaces`: its filled domain.
-/

open Hyperbolic Set

noncomputable section

namespace Manifold3.Pattern

namespace Realisation

variable {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} (R : Realisation G D σ)

/-- Two planes of a realisation are orthogonal exactly when the faces are adjacent. -/
theorem inner_wall_eq_zero_iff (a b : F) :
    (R.walls.wall a).inner (R.walls.wall b) = 0 ↔ D.Adj a b := by
  refine ⟨fun h => by_contra fun hn => ?_, R.inner_eq_zero a b⟩
  rcases eq_or_ne a b with rfl | hne
  · simp [Wall.inner_self] at h
  · have := R.inner_le a b hne hn
    change (R.wall a).inner (R.wall b) = 0 at h
    linarith

/-- The plane onto which an element moves the plane of a face is that of the image face. -/
theorem eq_smul_of_value_eq {g : G} {a b : F}
    (h : ∀ p, (R.walls.wall b).value (R.φ g p) = (R.walls.wall a).value p) : b = g • a := by
  refine R.walls.eq_of_value_eq fun p => ?_
  obtain ⟨q, rfl⟩ := (R.φ g).surjective p
  rw [h]
  exact R.value_smul g a q

end Realisation

namespace TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D σ V K N)

/-- The faces of a child kept from the parent. -/
def keptFaces (x : V) : Set (𝒯.Child x) := {a | ∃ k, a.1 = .inl k}

/-- The new faces of a child on one edge. -/
def edgeFaces (x y : V) : Set (𝒯.Child x) := {a | ∃ n, a.1 = .inr n ∧ 𝒯.edge n = (x, y)}

variable {x : V} (R : Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))

/-- The isometries of the stabiliser of an edge. -/
def edgeSymmetries (y : V) : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  ((MulAction.stabilizer G y).subgroupOf (MulAction.stabilizer G x)).map R.φ

/-- The kept faces are permuted. -/
theorem isPermutedBy_keptFaces : (R.walls.restrict (𝒯.keptFaces x)).IsPermutedBy R.φ.range := by
  rintro _ ⟨g, rfl⟩ ⟨a, k, hk⟩
  refine ⟨⟨g • a, (g : G) • k, ?_⟩, R.value_smul g a⟩
  show Sum.map _ _ a.1 = _
  rw [hk]
  rfl

/-- A forgotten face is a new face. -/
theorem exists_inr_of_notMem_keptFaces {a : 𝒯.Child x} (ha : a ∉ 𝒯.keptFaces x) :
    ∃ n, a.1 = .inr n := by
  rcases h : a.1 with k | n
  · exact absurd ⟨k, h⟩ ha
  · exact ⟨n, rfl⟩

/-- **The new faces of an edge are a class of forgotten planes.** -/
theorem isForgottenClass_edgeFaces (y : V) :
    R.walls.IsForgottenClass R.φ.range (𝒯.keptFaces x) (𝒯.edgeFaces x y)
      (𝒯.edgeSymmetries R y) where
  notMem := by
    rintro a ⟨n, hn, -⟩ ⟨k, hk⟩
    exact Sum.inl_ne_inr (hk.symm.trans hn)
  mem_of_inner := by
    rintro a ⟨n, hn, he⟩ b hb h
    obtain ⟨m, hm⟩ := 𝒯.exists_inr_of_notMem_keptFaces hb
    have hadj : 𝒯.D'.Adj a.1 b.1 := (R.inner_wall_eq_zero_iff a b).1 h
    rw [hn, hm] at hadj
    exact ⟨m, hm, (𝒯.edge_eq_of_adj hadj).symm.trans he⟩
  le := Subgroup.map_le_range _ _
  mem_iff := by
    rintro _ ⟨g, rfl⟩ a ⟨n, hn, he⟩ b hb
    obtain rfl := R.eq_smul_of_value_eq hb
    have hval : (g • a).1 = Sum.inr ((g : G) • n) := by
      show Sum.map _ _ a.1 = _
      rw [hn]
      rfl
    refine Iff.trans (b := (g : G) • y = y) ⟨?_, fun h => ⟨_, hval, ?_⟩⟩ ⟨fun h => ⟨g, h, rfl⟩, ?_⟩
    · rintro ⟨m, hm, hme⟩
      obtain rfl : (g : G) • n = m := Sum.inr_injective (hval.symm.trans hm)
      rw [𝒯.edge_smul, he] at hme
      exact congrArg Prod.snd hme
    · rw [𝒯.edge_smul, he]
      exact Prod.ext g.2 h
    · rintro ⟨g', hg', e⟩
      rw [R.injective e] at hg'
      exact hg'

/-- An edge has new faces. -/
theorem nonempty_edgeFaces {y : V} (hxy : 𝒯.T.Adj x y) : (𝒯.edgeFaces x y).Nonempty := by
  obtain ⟨n, hn⟩ := 𝒯.exists_edge x y hxy
  exact ⟨⟨.inr n, congrArg Prod.fst hn⟩, n, rfl, hn⟩

/-- A connected set of new faces of an edge gives linked planes. -/
theorem reflTransGen_of_preconnected {S : Set (K ⊕ N)} (hS : (𝒯.D'.induce S).Preconnected)
    (hv : ∀ a ∈ S, 𝒯.vertexOf a = x) {p : 𝒯.Child x → Prop}
    (hp : ∀ a : 𝒯.Child x, a.1 ∈ S → p a) {a b : 𝒯.Child x} (ha : a.1 ∈ S) (hb : b.1 ∈ S) :
    Relation.ReflTransGen (fun c d => (R.walls.wall c).inner (R.walls.wall d) = 0 ∧ p c ∧ p d)
      a b :=
  ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (hS ⟨a.1, ha⟩ ⟨b.1, hb⟩)).lift
    (fun c : S => (⟨c.1, hv c.1 c.2⟩ : 𝒯.Child x))
    fun c d h => ⟨(R.inner_wall_eq_zero_iff _ _).2 h, hp _ c.2, hp _ d.2⟩

/-- The new faces of an edge are linked. -/
theorem reflTransGen_edgeFaces (y : V) {a b : 𝒯.Child x} (ha : a ∈ 𝒯.edgeFaces x y)
    (hb : b ∈ 𝒯.edgeFaces x y) :
    Relation.ReflTransGen
      (fun c d => (R.walls.wall c).inner (R.walls.wall d) = 0 ∧ c ∈ 𝒯.edgeFaces x y) a b :=
  (𝒯.reflTransGen_of_preconnected R (𝒯.connected_edge x y)
    (by rintro _ ⟨n, rfl, hn⟩; exact congrArg Prod.fst hn) (fun _ h => h) ha hb).lift id
      fun _ _ h => ⟨h.1, h.2.1⟩

/-- **The filled domain of an edge is simply connected.** -/
theorem isSimplyConnected_filledDomain_edgeFaces {y : V} (hxy : 𝒯.T.Adj x y) :
    IsSimplyConnected
      (R.walls.filledDomain (𝒯.keptFaces x) (𝒯.edgeFaces x y) (𝒯.edgeSymmetries R y)) := by
  classical
  have hiff := R.inner_wall_eq_zero_iff
  refine (𝒯.isForgottenClass_edgeFaces R y).isSimplyConnected_filledDomain R.walls_isLocallyFinite
    R.walls_isPermutedBy (𝒯.isPermutedBy_keptFaces R) (𝒯.nonempty_edgeFaces hxy)
    (fun a ha b hb => 𝒯.reflTransGen_edgeFaces R y ha hb) (fun H _ ω h₁ h₂ h₃ => ?_)
    (fun k hk a ha b hb hak hbk => ?_) fun k hk l hl hkl => ?_
  · let e : ∀ n, 𝒯.edge n = (x, y) → 𝒯.Child x := fun n hn => ⟨.inr n, congrArg Prod.fst hn⟩
    have he : ∀ n hn, e n hn ∈ 𝒯.edgeFaces x y := fun n hn => ⟨n, rfl, hn⟩
    let ω' : N → N → H := fun m n => if h : 𝒯.edge m = (x, y) ∧ 𝒯.edge n = (x, y) then
      ω (e m h.1) (e n h.2) else 1
    have hω' : ∀ {m n} (hm : 𝒯.edge m = (x, y)) (hn : 𝒯.edge n = (x, y)),
        ω' m n = ω (e m hm) (e n hn) := fun hm hn => dif_pos ⟨hm, hn⟩
    have hE : ∀ {m n}, 𝒯.edge m = (x, y) → 𝒯.D'.Adj (.inr m) (.inr n) → 𝒯.edge n = (x, y) :=
      fun hm h => (𝒯.edge_eq_of_adj h).symm.trans hm
    obtain ⟨f, hf⟩ := 𝒯.simplyConnected_edge x y H ω' (fun m n hm h => by
        rw [hω' hm (hE hm h), hω' (hE hm h) hm]
        exact h₁ _ (he m hm) _ (he n (hE hm h)) ((hiff (e m hm) _).2 h))
      (fun m n r hm h h' h'' => by
        rw [hω' hm (hE hm h), hω' (hE hm h) (hE (hE hm h) h'), hω' (hE (hE hm h) h') hm]
        exact h₂ _ (he m hm) _ (he n (hE hm h)) _ (he r (hE (hE hm h) h')) ((hiff _ _).2 h)
          ((hiff _ _).2 h') ((hiff _ _).2 h''))
      (fun m n r t hm hmr hnt h h' h'' h''' hn₁ hn₂ => by
        have hn := hE hm h
        have hr := hE hn h'
        have ht := hE hr h''
        rw [hω' hm hn, hω' hn hr, hω' hr ht, hω' ht hm]
        exact h₃ _ (he m hm) _ (he n hn) _ (he r hr) _ (he t ht) ((hiff _ _).2 h)
          ((hiff _ _).2 h') ((hiff _ _).2 h'') ((hiff _ _).2 h''')
          (R.inner_le _ _ (fun he' => hmr (Sum.inr_injective (congrArg Subtype.val he'))) hn₁)
          (R.inner_le _ _ (fun he' => hnt (Sum.inr_injective (congrArg Subtype.val he'))) hn₂))
    refine ⟨fun a => Sum.elim (fun _ => 1) f a.1, ?_⟩
    rintro ⟨_, ha⟩ ⟨m, rfl, hm⟩ ⟨_, hb⟩ ⟨n, rfl, hn⟩ h
    exact (hω' hm hn).symm.trans (hf m n hm ((hiff _ _).1 h))
  · obtain ⟨k₀, hk₀⟩ := hk
    have hS : ∀ c : 𝒯.Child x, c ∈ 𝒯.edgeFaces x y → (R.walls.wall c).inner (R.walls.wall k) = 0 →
        c.1 ∈ {c | ∃ n, c = Sum.inr n ∧ 𝒯.edge n = (x, y) ∧ 𝒯.D'.Adj (.inl k₀) (.inr n)} := by
      rintro c ⟨n, hn, hne⟩ h
      have hadj : 𝒯.D'.Adj c.1 k.1 := (hiff c k).1 h
      rw [hn, hk₀] at hadj
      exact ⟨n, hn, hne, hadj.symm⟩
    exact 𝒯.reflTransGen_of_preconnected R (𝒯.connected_touch k₀ x y)
      (by rintro _ ⟨n, rfl, hn, -⟩; exact congrArg Prod.fst hn)
      (fun c ⟨n, hn, hne, h⟩ => ⟨⟨n, hn, hne⟩, (hiff c k).2 (by
        show 𝒯.D'.Adj c.1 k.1
        rw [hn, hk₀]
        exact h.symm)⟩) (hS a ha hak) (hS b hb hbk)
  · obtain ⟨⟨k₀, hk₀⟩, a, ⟨n, hn, hne⟩, hak⟩ := hk
    obtain ⟨⟨l₀, hl₀⟩, b, ⟨m, hm, hme⟩, hbl⟩ := hl
    have h₁ : 𝒯.D'.Adj k.1 l.1 := (hiff k l).1 hkl
    have h₂ : 𝒯.D'.Adj a.1 k.1 := (hiff a k).1 hak
    have h₃ : 𝒯.D'.Adj b.1 l.1 := (hiff b l).1 hbl
    rw [hk₀, hl₀] at h₁
    rw [hn, hk₀] at h₂
    rw [hm, hl₀] at h₃
    obtain ⟨r, hr, hrk, hrl⟩ := 𝒯.exists_common_touch h₁ h₂.symm h₃.symm (hne.trans hme.symm)
    refine ⟨⟨.inr r, congrArg Prod.fst (hr.trans hne)⟩, ⟨r, rfl, hr.trans hne⟩,
      (hiff _ _).2 ?_, (hiff _ _).2 ?_⟩
    · show 𝒯.D'.Adj (.inr r) k.1
      rw [hk₀]
      exact hrk.symm
    · show 𝒯.D'.Adj (.inr r) l.1
      rw [hl₀]
      exact hrl.symm

end TreeOfPieces

end Manifold3.Pattern

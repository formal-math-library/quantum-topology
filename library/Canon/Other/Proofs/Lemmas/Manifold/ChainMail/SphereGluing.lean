import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Manifolds glued from pieces along spheres

Finitely many closed oriented three-manifolds, with pairs of topological discs removed, are glued
along the boundary spheres of each pair by the identity of the parameters. The discs of a pair
induce opposite orientations, so that the pieces keep theirs.

## Main definitions

* `SphereGluingData`: pairs of discs in finitely many pieces;
* `SphereGluingData.IsGluedBy`, `SphereGluingData.IsGlued`: a manifold so obtained.

## Main results

* `SphereGluingData.IsGlued.areOrientedHomeomorphic`: the same data give one manifold.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Pairs of disjoint discs in finitely many closed oriented three-manifolds, those of a pair of
opposite orientations. -/
structure SphereGluingData (ι σ : Type) where
  /-- The pieces. -/
  part : ι → ClosedOrientedManifold 3
  /-- The piece containing each of the two discs of a pair. -/
  piece : σ → Bool → ι
  /-- The discs. -/
  disc : ∀ s b, E → (part (piece s b)).carrier
  isOpenEmbedding : ∀ s b, IsOpenEmbedding (disc s b)
  orientation_true : ∀ s, IsTopologicallyOrientationPreserving (standardOrientation 3)
    (part (piece s true)).orientation (disc s true)
  orientation_false : ∀ s, IsTopologicallyOrientationPreserving (standardOrientation 3)
    (-(part (piece s false)).orientation) (disc s false)
  disjoint : Pairwise fun u v : σ × Bool => Disjoint
    (Sigma.mk (β := fun a => (part a).carrier) (piece u.1 u.2) '' (disc u.1 u.2 '' closedBall 0 1))
    (Sigma.mk (piece v.1 v.2) '' (disc v.1 v.2 '' closedBall 0 1))

namespace SphereGluingData

variable {ι σ : Type} (D : SphereGluingData ι σ)

/-- The disjoint union of the pieces. -/
abbrev Parts : Type := Σ a, (D.part a).carrier

/-- A disc as a map into the disjoint union. -/
def discIn (s : σ) (b : Bool) (v : E) : D.Parts := ⟨D.piece s b, D.disc s b v⟩

theorem isOpenEmbedding_discIn (s : σ) (b : Bool) : IsOpenEmbedding (D.discIn s b) :=
  (IsOpenEmbedding.sigmaMk (σ := fun a => (D.part a).carrier) (i := D.piece s b)).comp
    (D.isOpenEmbedding s b)

/-- The pieces without the open balls. -/
def exterior : Set D.Parts := (⋃ (s) (b), D.discIn s b '' ball 0 1)ᶜ

/-- A piece without the closed balls. -/
def interior [Finite σ] (a : ι) : TopologicalSpace.Opens (D.part a).carrier :=
  ⟨Sigma.mk (β := fun a => (D.part a).carrier) a ⁻¹'
      (⋃ (s) (b), D.discIn s b '' closedBall 0 1)ᶜ,
    ((isClosed_iUnion_of_finite fun s => isClosed_iUnion_of_finite fun b =>
      ((isCompact_closedBall (0 : E) 1).image
        (D.isOpenEmbedding_discIn s b).continuous).isClosed).isOpen_compl).preimage
      (continuous_sigmaMk (σ := fun a => (D.part a).carrier) (i := a))⟩

/-- The map of the disjoint union of the pieces given by maps of the pieces. -/
abbrev gluingMap {κ : Type} (Q : κ → ClosedOrientedManifold 3) (q : ι → κ)
    (f : ∀ a, (D.part a).carrier → (Q (q a)).carrier) : D.Parts → Σ c, (Q c).carrier :=
  Sigma.map (β₂ := fun c => (Q c).carrier) q f

/-- The maps `f` exhibit the manifolds `Q` as the pieces without the open balls, glued by
identifying the two boundary points of a pair with the same parameter; `q` tells where each piece
goes. -/
structure IsGluedBy [Finite σ] {κ : Type} (Q : κ → ClosedOrientedManifold 3) (q : ι → κ)
    (f : ∀ a, (D.part a).carrier → (Q (q a)).carrier) : Prop where
  continuousOn : ContinuousOn (D.gluingMap Q q f) D.exterior
  surjOn : SurjOn (D.gluingMap Q q f) D.exterior univ
  eq_iff : ∀ x ∈ D.exterior, ∀ y ∈ D.exterior,
    D.gluingMap Q q f x = D.gluingMap Q q f y ↔
      x = y ∨ ∃ s b, ∃ v ∈ sphere (0 : E) 1, x = D.discIn s b v ∧ y = D.discIn s (!b) v
  orientation : ∀ a, IsTopologicallyOrientationPreserving
    ((D.part a).orientation.restrict (D.interior a)) (Q (q a)).orientation
    fun x : D.interior a => f a x

/-- The manifold `N` is glued from the data. -/
def IsGlued [Finite σ] (N : ClosedOrientedManifold 3) : Prop :=
  ∃ f, D.IsGluedBy (fun _ : Unit => N) (fun _ => ()) f

/-- The data with only the pairs of the family `k`. -/
abbrev comap {σ₀ : Type} (k : σ₀ → σ) (hk : Injective k) : SphereGluingData ι σ₀ where
  part := D.part
  piece s := D.piece (k s)
  disc s := D.disc (k s)
  isOpenEmbedding s := D.isOpenEmbedding (k s)
  orientation_true s := D.orientation_true (k s)
  orientation_false s := D.orientation_false (k s)
  disjoint x y h := D.disjoint (i := (k x.1, x.2)) (j := (k y.1, y.2)) fun e =>
    h (Prod.ext (hk (congrArg Prod.fst e)) (congrArg Prod.snd e :))

variable {D}

theorem eq_of_discIn_eq {s s' : σ} {b b' : Bool} {v w : E} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : D.discIn s b v = D.discIn s' b' w) : s = s' ∧ b = b' ∧ v = w := by
  obtain ⟨rfl, rfl⟩ : s = s' ∧ b = b' := by
    by_contra hne
    exact disjoint_left.1 (D.disjoint (i := (s, b)) (j := (s', b')) (by simpa using hne))
      ⟨_, mem_image_of_mem _ (mem_closedBall_zero_iff.2 hv), rfl⟩
      ⟨_, mem_image_of_mem _ (mem_closedBall_zero_iff.2 hw), h.symm⟩
  exact ⟨rfl, rfl, (D.isOpenEmbedding_discIn s b).injective h⟩

theorem isCompact_exterior [Finite ι] : IsCompact D.exterior := by
  refine (IsOpen.isClosed_compl ?_).isCompact
  exact isOpen_iUnion fun s => isOpen_iUnion fun b =>
    (D.isOpenEmbedding_discIn s b).isOpenMap _ isOpen_ball

/-- Two manifolds to be glued along one sphere: a disc of the first preserving and a disc of the
second reversing orientation. -/
def pair (P Q : ClosedOrientedManifold 3) (i : E → P.carrier) (j : E → Q.carrier)
    (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (oi : IsTopologicallyOrientationPreserving (standardOrientation 3) P.orientation i)
    (oj : IsTopologicallyOrientationPreserving (standardOrientation 3) (-Q.orientation) j) :
    SphereGluingData Bool Unit where
  part | true => P | false => Q
  piece _ b := b
  disc | _, true => i | _, false => j
  isOpenEmbedding | _, true => hi | _, false => hj
  orientation_true _ := oi
  orientation_false _ := oj
  disjoint := fun u v huv => disjoint_left.2 fun z hu hv => huv <| by
    obtain ⟨x, -, rfl⟩ := hu
    obtain ⟨y, -, hy⟩ := hv
    exact Prod.ext rfl (congrArg Sigma.fst hy).symm

theorem mem_exterior_iff {x : D.Parts} :
    x ∈ D.exterior ↔ ∀ s b, ∀ v : E, ‖v‖ < 1 → x ≠ D.discIn s b v := by
  simp only [exterior, mem_compl_iff, mem_iUnion, mem_image, mem_ball_zero_iff, not_exists,
    not_and]
  exact ⟨fun h s b v hv e => h s b v hv e.symm, fun h s b v hv e => h s b v hv e.symm⟩

variable [Finite σ]

theorem mk_mem_exterior_of_mem_interior {a : ι} {x : (D.part a).carrier} (hx : x ∈ D.interior a) :
    (⟨a, x⟩ : D.Parts) ∈ D.exterior := by
  refine mem_exterior_iff.2 fun s b v hv e => hx ?_
  exact mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨b, v, mem_closedBall_zero_iff.2 hv.le, e.symm⟩⟩

theorem notMem_interior_of_eq_discIn {a : ι} {x : (D.part a).carrier} {s : σ} {b : Bool} {v : E}
    (hv : ‖v‖ ≤ 1) (h : (⟨a, x⟩ : D.Parts) = D.discIn s b v) : x ∉ D.interior a := fun hx =>
  hx (mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨b, v, mem_closedBall_zero_iff.2 hv, h.symm⟩⟩)

/-- The interior points of the pieces are dense in the pieces without the open balls. -/
theorem exterior_subset_closure :
    D.exterior ⊆ closure {x : D.Parts | x.2 ∈ D.interior x.1} := by
  intro x hx
  by_cases hi : x.2 ∈ D.interior x.1
  · exact subset_closure hi
  obtain ⟨s, hs⟩ := mem_iUnion.1 (not_not.1 hi)
  obtain ⟨b, v, hv, hxv⟩ := mem_iUnion.1 hs
  rw [mem_closedBall_zero_iff] at hv
  have hv1 : ‖v‖ = 1 := le_antisymm hv (not_lt.1 fun h =>
    mem_exterior_iff.1 hx s b v h hxv.symm)
  set others : Set D.Parts :=
    ⋃ (u : σ × Bool) (_ : u ≠ (s, b)), D.discIn u.1 u.2 '' closedBall 0 1
  have hoth : IsClosed others := isClosed_iUnion_of_finite fun u => isClosed_iUnion_of_finite
    fun _ => ((isCompact_closedBall (0 : E) 1).image
      (D.isOpenEmbedding_discIn u.1 u.2).continuous).isClosed
  have hcont : Continuous fun t : ℝ => D.discIn s b ((1 + t) • v) :=
    (D.isOpenEmbedding_discIn s b).continuous.comp (by fun_prop)
  have h0 : D.discIn s b ((1 + (0 : ℝ)) • v) ∉ others := by
    rw [add_zero, one_smul]
    rintro h
    obtain ⟨u, hu⟩ := mem_iUnion.1 h
    obtain ⟨hne, w, hw, e⟩ := mem_iUnion.1 hu
    obtain ⟨h1, h2, -⟩ := eq_of_discIn_eq (mem_closedBall_zero_iff.1 hw) hv e
    exact hne (Prod.ext h1 h2)
  refine mem_closure_of_tendsto (x := D.discIn s b v) ((hcont.tendsto' (0 : ℝ) _
    (by rw [add_zero, one_smul])).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_ |>
    fun h => ((show D.discIn s b v = x from hxv) ▸ h : x ∈ closure _)
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((hoth.isOpen_compl.preimage hcont).mem_nhds h0), self_mem_nhdsWithin] with t ht ht0
  intro h
  obtain ⟨s', hs'⟩ := mem_iUnion.1 h
  obtain ⟨b', w, hw, e⟩ := mem_iUnion.1 hs'
  by_cases hne : (s', b') = (s, b)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hne
    have := congrArg norm ((D.isOpenEmbedding_discIn s' b').injective e)
    rw [norm_smul, Real.norm_of_nonneg (by linarith [mem_Ioi.1 ht0] : (0 : ℝ) ≤ 1 + t), hv1]
      at this
    linarith [mem_closedBall_zero_iff.1 hw, mem_Ioi.1 ht0]
  · exact ht (mem_iUnion.2 ⟨(s', b'), mem_iUnion.2 ⟨hne, w, hw, e⟩⟩)

variable {κ : Type} {Q : κ → ClosedOrientedManifold 3} {q : ι → κ}
  {f : ∀ a, (D.part a).carrier → (Q (q a)).carrier}

/-- The gluing map of a piece is injective off the closed balls. -/
theorem IsGluedBy.injOn_interior (h : D.IsGluedBy Q q f) (a : ι) : InjOn (f a) (D.interior a) := by
  intro x hx y hy e
  rcases (h.eq_iff _ (mk_mem_exterior_of_mem_interior hx) _ (mk_mem_exterior_of_mem_interior hy)).1
    (congrArg (Sigma.mk (β := fun c => (Q c).carrier) (q a)) e) with e' | ⟨s, b, v, hv, e', -⟩
  · exact eq_of_heq (Sigma.mk.inj e').2
  · exact absurd hx (notMem_interior_of_eq_discIn (mem_sphere_zero_iff_norm.1 hv).le e')

/-- The gluing map of a piece is continuous off the closed balls. -/
theorem IsGluedBy.continuousOn_interior (h : D.IsGluedBy Q q f) (a : ι) :
    ContinuousOn (f a) (D.interior a) :=
  (continuousOn_iff_continuous_domRestrict.2 (h.orientation a).1)

/-- The gluing map of a piece preserves orientation off the closed balls. -/
theorem IsGluedBy.at_interior (h : D.IsGluedBy Q q f) {a : ι} {x : (D.part a).carrier}
    (hx : x ∈ D.interior a) :
    IsTopologicallyOrientationPreservingAt (D.part a).orientation (Q (q a)).orientation (f a) x :=
  (isTopologicallyOrientationPreservingAt_restrict_iff (⟨x, hx⟩ : D.interior a)).1
    ((h.orientation a).at _)

variable {N N' : ClosedOrientedManifold 3} {f : ∀ a, (D.part a).carrier → N.carrier}
  {f' : ∀ a, (D.part a).carrier → N'.carrier}

/-- Two manifolds glued from the same data are homeomorphic compatibly with the gluing maps. -/
theorem IsGluedBy.exists_homeomorph [Finite ι]
    (h : D.IsGluedBy (fun _ : Unit => N) (fun _ => ()) f)
    (h' : D.IsGluedBy (fun _ : Unit => N') (fun _ => ()) f') :
    ∃ e : N.carrier ≃ₜ N'.carrier, ∀ x ∈ D.exterior, e (f x.1 x.2) = f' x.1 x.2 := by
  have hF : ∀ {P : ClosedOrientedManifold 3} {k : ∀ a, (D.part a).carrier → P.carrier},
      D.IsGluedBy (fun _ : Unit => P) (fun _ => ()) k →
      ContinuousOn (fun x : D.Parts => k x.1 x.2) D.exterior := fun {P k} hk =>
    ((continuous_sigma (fun _ => continuous_id) :
      Continuous fun z : Σ _ : Unit, P.carrier => z.2)).comp_continuousOn hk.continuousOn
  have heq : ∀ {P : ClosedOrientedManifold 3} {k : ∀ a, (D.part a).carrier → P.carrier},
      D.IsGluedBy (fun _ : Unit => P) (fun _ => ()) k → ∀ x ∈ D.exterior, ∀ y ∈ D.exterior,
      (k x.1 x.2 = k y.1 y.2 ↔
        x = y ∨ ∃ s b, ∃ v ∈ sphere (0 : E) 1, x = D.discIn s b v ∧ y = D.discIn s (!b) v) :=
    fun {P k} hk x hx y hy =>
      Iff.trans ⟨fun e => congrArg (Sigma.mk (β := fun _ : Unit => P.carrier) ()) e,
        fun e => congrArg Sigma.snd e⟩ (hk.eq_iff x hx y hy)
  have hsurj : ∀ y, ∃ x ∈ D.exterior, f x.1 x.2 = y := fun y => by
    obtain ⟨x, hx, e⟩ := h.surjOn (mem_univ (⟨(), y⟩ : Σ _ : Unit, N.carrier))
    exact ⟨x, hx, congrArg Sigma.snd e⟩
  choose g hgm hg using hsurj
  have key : ∀ x ∈ D.exterior, f' (g (f x.1 x.2)).1 (g (f x.1 x.2)).2 = f' x.1 x.2 := fun x hx =>
    (heq h' _ (hgm _) _ hx).2 ((heq h _ (hgm _) _ hx).1 (hg (f x.1 x.2)))
  have hcont : Continuous fun y => f' (g y).1 (g y).2 := by
    refine continuous_iff_isClosed.2 fun C hC => ?_
    have hA : IsCompact (D.exterior ∩ (fun x : D.Parts => f' x.1 x.2) ⁻¹' C) :=
      D.isCompact_exterior.of_isClosed_subset
        ((hF h').preimage_isClosed_of_isClosed
          (isCompact_exterior (D := D)).isClosed hC) inter_subset_left
    convert (hA.image_of_continuousOn ((hF h).mono inter_subset_left)).isClosed using 1
    ext y
    refine ⟨fun hy => ⟨g y, ⟨hgm y, hy⟩, hg y⟩, ?_⟩
    rintro ⟨x, ⟨hx, hxC⟩, rfl⟩
    show f' _ _ ∈ C
    rw [key x hx]
    exact hxC
  have hbij : Bijective fun y => f' (g y).1 (g y).2 := by
    refine ⟨fun y z hyz => ?_, fun y' => ?_⟩
    · rw [← hg y, ← hg z]
      exact (heq h _ (hgm y) _ (hgm z)).2 ((heq h' _ (hgm y) _ (hgm z)).1 hyz)
    · obtain ⟨x, hx, e⟩ := h'.surjOn (mem_univ (⟨(), y'⟩ : Σ _ : Unit, N'.carrier))
      exact ⟨f x.1 x.2, (key x hx).trans (congrArg Sigma.snd e)⟩
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij), key⟩

/-- The same data give only one oriented manifold. -/
theorem IsGlued.areOrientedHomeomorphic [Finite ι] (h : D.IsGlued N) (h' : D.IsGlued N') :
    AreOrientedHomeomorphic N.orientation N'.orientation := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  obtain ⟨e, he⟩ := hf.exists_homeomorph hf'
  refine ⟨e, isTopologicallyOrientationPreserving_of_dense e.continuous e.injective
    (S := (fun x : D.Parts => f x.1 x.2) '' {x | x.2 ∈ D.interior x.1}) (fun y => ?_) ?_⟩
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ D.exterior, f x.1 x.2 = y :=
      let ⟨x, hx, e⟩ := hf.surjOn (mem_univ (⟨(), y⟩ : Σ _ : Unit, N.carrier))
      ⟨x, hx, congrArg Sigma.snd e⟩
    refine (ContinuousWithinAt.mem_closure_image ?_ (exterior_subset_closure hx))
    exact (((continuous_sigma (fun _ => continuous_id) :
      Continuous fun z : Σ _ : Unit, N.carrier => z.2)).comp_continuousOn hf.continuousOn
      |>.continuousWithinAt hx).mono fun z hz => mk_mem_exterior_of_mem_interior hz
  · rintro _ ⟨⟨a, x⟩, hx, rfl⟩
    refine (isTopologicallyOrientationPreservingAt_comp_iff (D.interior a).isOpen hx
      (hf.continuousOn_interior a) (hf.injOn_interior a) isOpen_univ (mem_univ _)
      e.continuous.continuousOn e.injective.injOn (hf.at_interior hx)).1
      ((hf'.at_interior hx).congr ?_)
    filter_upwards [(D.interior a).isOpen.mem_nhds hx] with z hz
    exact (he ⟨a, z⟩ (mk_mem_exterior_of_mem_interior hz)).symm

end SphereGluingData

end Canon

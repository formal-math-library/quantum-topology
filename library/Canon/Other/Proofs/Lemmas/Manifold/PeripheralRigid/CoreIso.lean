import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.PathIsoOps
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SideLabels
import Canon.Other.Proofs.Lemmas.Topology.HomeomorphPaste
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Canon.Other.Proofs.Lemmas.Topology.SurfaceBand
import Canon.Other.Proofs.Lemmas.Topology.UniversalCoverPaths

/-!
# The correspondence on the cores of two cuts

Two spaces with corresponding path classes between boundary points have banded surfaces that the
boundary map and a homeomorphism of the surfaces match, the correspondence carries the classes of
the surface to their images and respects vertex labels that tell which classes miss the surfaces.
Then the cores have edges matched by the two maps, and their path classes correspond along the
homeomorphism of the edges, as restrictions of classes of the whole spaces.

## Main results

* `Canon.SurfaceBand.exists_core_class_iff`: the classes that come from the core.
* `Canon.SurfaceBand.exists_core_boundaryPathIso`
-/

noncomputable section

open Set Function Topology Filter
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic renaming Quotient.mk → cls

namespace Canon

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- The inclusion of a subset. -/
private abbrev sub {X : Type*} [TopologicalSpace X] (s : Set X) : C(s, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private theorem map_symm'' {N : Type*} [TopologicalSpace N] {x y : N} (f : C(N, M))
    (γ : Quotient x y) : γ.symm.map f = (γ.map f).symm := by
  induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
  exact congrArg cls (Path.ext rfl)

/-- A correspondence read with the target boundary in another space. -/
private def retarget {A A' B' : Type*} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B'] {i : C(A, M)} {i' : C(A', M')} {b : C(A, A')}
    (Θ : BoundaryPathIso i i' b) {j' : C(B', M')} {b₂ : C(A, B')}
    (h : ∀ x, j' (b₂ x) = i' (b x)) : BoundaryPathIso i j' b₂ where
  toEquiv x y := (Θ.toEquiv x y).trans
    { toFun := fun γ => γ.cast (h x) (h y)
      invFun := fun γ => γ.cast (h x).symm (h y).symm
      left_inv := fun γ => by simp
      right_inv := fun γ => by simp }
  map_trans x y z γ δ := by
    show (Θ.toEquiv x z (γ.trans δ)).cast (h x) (h z) = _
    rw [Θ.map_trans, quotient_cast_trans _ _ (h x) (h y) (h z)]
    rfl
  map_boundary x y α := by
    show (Θ.toEquiv x y (α.map i)).cast (h x) (h y) = _
    rw [Θ.map_boundary]
    induction α using Path.Homotopic.Quotient.ind with | mk η => ?_
    exact congrArg cls (Path.ext (funext fun t => (h (η t)).symm))

/-- Moved along paths of the boundary a correspondence is the old one. -/
private theorem conj_of_boundary {A A' : Type*} [TopologicalSpace A] [TopologicalSpace A']
    {i : C(A, M)} {i' : C(A', M')} {b : C(A, A')} (Θ : BoundaryPathIso i i' b) {a c a₁ c₁ : A}
    {X Y : M} {X' Y' : M'} (hX : X = i a) (hY : Y = i c) (hX' : X' = i' (b a))
    (hY' : Y' = i' (b c)) {f : Quotient X (i a₁)} {g : Quotient Y (i c₁)}
    {f' : Quotient X' (i' (b a₁))} {g' : Quotient Y' (i' (b c₁))} (α : Quotient a a₁)
    (β : Quotient c c₁) (hf : f = (α.map i).cast hX rfl) (hg : g = (β.map i).cast hY rfl)
    (hf' : f' = ((α.map b).map i').cast hX' rfl) (hg' : g' = ((β.map b).map i').cast hY' rfl)
    (γ : Quotient X Y) :
    (conjClassEquiv f' g').symm (Θ.toEquiv a₁ c₁ (conjClassEquiv f g γ)) =
      (Θ.toEquiv a c (γ.cast hX.symm hY.symm)).cast hX' hY' := by
  subst hX hY hX' hY' hf hg hf' hg'
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
  rw [Equiv.symm_apply_eq]
  show Θ.toEquiv a₁ c₁ ((α.map i).symm.trans (γ.trans (β.map i))) =
    ((α.map b).map i').symm.trans ((Θ.toEquiv a c γ).trans ((β.map b).map i'))
  rw [Θ.map_trans, Θ.map_trans, ← map_symm'', Θ.map_boundary, Θ.map_boundary, map_symm'',
    map_symm'']

/-- A class of paths is off a set when it is that of a path off it. -/
private def OffClass (S : Set M) {x y : M} (γ : Quotient x y) : Prop :=
  ∃ η : Path x y, (∀ t, η t ∉ S) ∧ γ = cls η

private theorem offClass_cast {S : Set M} {x y x' y' : M} (γ : Quotient x y) (hx : x' = x)
    (hy : y' = y) : OffClass S (γ.cast hx hy) ↔ OffClass S γ := by
  subst hx hy
  simp

private theorem OffClass.trans {S : Set M} {x y z : M} {γ : Quotient x y} {δ : Quotient y z}
    (hγ : OffClass S γ) (hδ : OffClass S δ) : OffClass S (γ.trans δ) := by
  obtain ⟨η, hη, rfl⟩ := hγ
  obtain ⟨ζ, hζ, rfl⟩ := hδ
  refine ⟨η.trans ζ, fun t => ?_, (Path.Homotopic.Quotient.mk_trans η ζ).symm⟩
  have ht : (η.trans ζ) t ∈ range (η.trans ζ) := mem_range_self t
  rw [Path.trans_range] at ht
  rcases ht with ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [← hr]
  exacts [hη r, hζ r]

private theorem OffClass.symm {S : Set M} {x y : M} {γ : Quotient x y} (hγ : OffClass S γ) :
    OffClass S γ.symm := by
  obtain ⟨η, hη, rfl⟩ := hγ
  exact ⟨η.symm, fun t => hη _, (Path.Homotopic.Quotient.mk_symm η).symm⟩

private theorem offClass_conj {S : Set M} {x y a c : M} {f : Quotient x a} {g : Quotient y c}
    (hf : OffClass S f) (hg : OffClass S g) (γ : Quotient x y) :
    OffClass S (conjClassEquiv f g γ) ↔ OffClass S γ := by
  refine ⟨fun h => ?_, fun h => hf.symm.trans (h.trans hg)⟩
  rw [← (conjClassEquiv f g).symm_apply_apply γ]
  exact hf.trans (h.trans hg.symm)

namespace SurfaceBand

variable {A₀ S : Set M} {A₀' S' : Set M'} {u : SurfaceBand A₀ S} {u' : SurfaceBand A₀' S'}

/-- A class between points of the core comes from it exactly when it misses the surface. -/
theorem exists_core_class_iff {N : Type*} [TopologicalSpace N] {B T : Set N}
    (v : SurfaceBand B T) (x y : v.core) (γ : Quotient (x : N) y) :
    (∃ δ : Quotient x y, δ.map ⟨Subtype.val, continuous_subtype_val⟩ = γ) ↔
      ∃ η : Path (x : N) y, (∀ t, η t ∉ T) ∧ γ = cls η := by
  rw [exists_map_subtype_eq_iff]
  refine ⟨fun ⟨η, hη, he⟩ => ⟨η, fun t => v.core_subset_compl (hη t), he⟩,
    fun ⟨η, hη, he⟩ => ?_⟩
  obtain ⟨η', hη', hh⟩ := v.exists_path_core x.2 y.2 η hη
  exact ⟨η', hη', he.trans (Path.Homotopic.Quotient.eq.2 hh)⟩

/-- Path classes between points of the edges of the cores correspond, in the spaces and in the
cores; in the spaces as before between points of the boundary, and as in the cores for paths
there. -/
theorem exists_core_boundaryPathIso [CompactSpace M] [T2Space M'] [PathConnectedSpace M]
    (hA : IsClosed A₀) (hS : IsClosed S) [LocallyPathConnectedSpace A₀]
    [LocallyPathConnectedSpace S] {W W' : Type*} [TopologicalSpace W] [TopologicalSpace W']
    {p : W → M} (hp : IsUniversalCover p) {p' : W' → M'} (hp' : IsUniversalCover p')
    (b : A₀ ≃ₜ A₀') (g : S ≃ₜ S') {ε : S → Bool} (hε : IsLocallyConstant ε)
    (hgA : ∀ x : S, (g x : M') ∈ A₀' ↔ (x : M) ∈ A₀)
    (hb : ∀ q (ha : u.band q ∈ A₀),
      (b ⟨u.band q, ha⟩ : M') = u'.band (g q.1, turn (ε q.1) q.2))
    (Θ : BoundaryPathIso (⟨Subtype.val, continuous_subtype_val⟩ : C(A₀, M))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A₀', M')) (b : C(A₀, A₀')))
    (hSA : ∀ x ∈ S, ∃ a ∈ A₀, JoinedIn S x a)
    (hΘg : ∀ (a c : A₀) (η : Path (a : M) c) (η' : Path (b a : M') (b c)),
      (∀ t, ∃ h : η t ∈ S, η' t = g ⟨η t, h⟩) → Θ.toEquiv a c (cls η) = cls η')
    (a₀ : A₀) {V : Type*} {actV : FundamentalGroup M (a₀ : M) → V → V}
    {actV' : FundamentalGroup M' (b a₀ : M') → V → V} (Lc : Labelling actV Sᶜ)
    (Lc' : Labelling actV' S'ᶜ)
    (hlab : ∀ (a : A₀) (ha : (a : M) ∈ Sᶜ) (ha' : (b a : M') ∈ S'ᶜ)
      (γ : Quotient (a₀ : M) a), Lc'.toFun (b a) ha' (Θ.toEquiv a₀ a γ) = Lc.toFun a ha γ)
    (hclass : ∀ (x y : ↥Sᶜ) (q : Quotient (a₀ : M) x) (γ : Quotient (x : M) y),
      (∃ δ : Quotient x y, δ.map ⟨Subtype.val, continuous_subtype_val⟩ = γ) ↔
        Lc.toFun y y.2 (q.trans γ) = Lc.toFun x x.2 q)
    (hclass' : ∀ (x y : ↥S'ᶜ) (q : Quotient (b a₀ : M') x) (γ : Quotient (x : M') y),
      (∃ δ : Quotient x y, δ.map ⟨Subtype.val, continuous_subtype_val⟩ = γ) ↔
        Lc'.toFun y y.2 (q.trans γ) = Lc'.toFun x x.2 q)
    (hinj : ∀ x y : u.core, Injective fun γ : Quotient x y =>
      γ.map (⟨Subtype.val, continuous_subtype_val⟩ : C(u.core, M)))
    (hinj' : ∀ x y : u'.core, Injective fun γ : Quotient x y =>
      γ.map (⟨Subtype.val, continuous_subtype_val⟩ : C(u'.core, M'))) :
    ∃ b₁ : u.edge ≃ₜ u'.edge,
      (∀ (x : u.edge) (h : (x : M) ∈ A₀), (b₁ x : M') = b ⟨x, h⟩) ∧
      (∀ q, |(q.2 : ℝ)| = 1 → ∀ h : u.band q ∈ u.edge,
        (b₁ ⟨u.band q, h⟩ : M') = u'.band (g q.1, turn (ε q.1) q.2)) ∧
      ∃ (Θ₂ : BoundaryPathIso (⟨Subtype.val, continuous_subtype_val⟩ : C(u.edge, M))
          (⟨Subtype.val, continuous_subtype_val⟩ : C(u'.edge, M')) (b₁ : C(u.edge, u'.edge)))
        (Θc : BoundaryPathIso (ContinuousMap.inclusion u.edge_subset_core)
          (ContinuousMap.inclusion u'.edge_subset_core) (b₁ : C(u.edge, u'.edge))),
        (∀ (x y : u.edge) (hx : (x : M) ∈ A₀) (hy : (y : M) ∈ A₀) (p : Path (x : M) y)
          (q : Path (b ⟨x, hx⟩ : M') (b ⟨y, hy⟩)) (q₂ : Path (b₁ x : M') (b₁ y)),
          Θ.toEquiv ⟨x, hx⟩ ⟨y, hy⟩ (cls p) = cls q → (∀ t, q₂ t = q t) →
            Θ₂.toEquiv x y (cls p) = cls q₂) ∧
        ∀ (x y : u.edge) (p : Path (ContinuousMap.inclusion u.edge_subset_core x)
            (ContinuousMap.inclusion u.edge_subset_core y))
          (q : Path (ContinuousMap.inclusion u'.edge_subset_core (b₁ x))
            (ContinuousMap.inclusion u'.edge_subset_core (b₁ y))),
          Θc.toEquiv x y (cls p) = cls q →
            Θ₂.toEquiv x y (cls (p.map continuous_subtype_val)) =
              cls (q.map continuous_subtype_val) := by
  classical
  -- a boundary point goes into the band only from the band
  have hband : ∀ (a : A₀) q', (b a : M') = u'.band q' →
      ∃ q, (a : M) = u.band q ∧ q' = (g q.1, turn (ε q.1) q.2) := by
    intro a q' he
    let x := g.symm q'.1
    have hgx : g x = q'.1 := g.apply_symm_apply _
    have hx : (x : M) ∈ A₀ := (hgA x).1 (by rw [hgx, ← u'.band_mem_iff q', ← he]; exact (b a).2)
    let q : S × Icc (-2 : ℝ) 2 := (x, turn (ε x) q'.2)
    have hq : (g q.1, turn (ε q.1) q.2) = q' := Prod.ext hgx (turn_turn _ _)
    have hqA : u.band q ∈ A₀ := (u.band_mem_iff q).2 hx
    refine ⟨q, ?_, hq.symm⟩
    have : b a = b ⟨u.band q, hqA⟩ := Subtype.ext (by rw [hb q hqA, hq, he])
    exact congrArg Subtype.val (b.injective this)
  have hcore : ∀ a : A₀, (b a : M') ∈ u'.core ↔ (a : M) ∈ u.core := by
    intro a
    refine not_congr ⟨fun ⟨q', hq', he⟩ => ?_, fun ⟨q, hq, he⟩ => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := hband a q' he.symm
      exact ⟨q, by simpa using hq', hq.symm⟩
    · have hqA : u.band q ∈ A₀ := he ▸ a.2
      refine ⟨_, ?_, ((congrArg (fun z => (b z : M')) (show a = ⟨u.band q, hqA⟩ from
        Subtype.ext he.symm)).trans (hb q hqA)).symm⟩
      simpa using hq
  have hmemS : ∀ a : A₀, (b a : M') ∈ S' → (a : M) ∈ S := fun a h => by
    obtain ⟨q, hq, he⟩ := hband a _ (u'.band_zero ⟨_, h⟩).symm
    rw [hq, u.band_mem_iff_mem]
    have := congrArg (fun r => |(r.2 : ℝ)|) he
    simpa using this.symm
  have hbS : ∀ (a : A₀) (h : (a : M) ∈ S), (b a : M') = g ⟨a, h⟩ := fun a h => by
    have hm : u.band (⟨a, h⟩, ⟨0, by norm_num⟩) ∈ A₀ := by rw [u.band_zero]; exact a.2
    have := hb _ hm
    rw [show (⟨_, hm⟩ : A₀) = a from Subtype.ext (u.band_zero _)] at this
    rw [this, show turn (ε ⟨a, h⟩) ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ from
      Subtype.ext (by cases ε ⟨a, h⟩ <;> simp [turn]), u'.band_zero]
  -- the homeomorphism of the edges
  have hone : IsClosed (u.band '' {q | |(q.2 : ℝ)| = 1}) := u.isClosedEmbedding.isClosedMap _
    (isClosed_eq (continuous_subtype_val.comp continuous_snd).abs continuous_const)
  have : CompactSpace u.edge := isCompact_iff_compactSpace.1
    ((hA.inter u.isClosed_core).union hone).isCompact
  let eA : ↥(Subtype.val ⁻¹' A₀ : Set u.edge) ≃ₜ ↥(Subtype.val ⁻¹' A₀' : Set u'.edge) :=
    { toFun := fun z => ⟨⟨b ⟨z.1.1, z.2⟩, .inl ⟨(b _).2, (hcore _).2 (u.edge_subset_core z.1.2)⟩⟩,
        (b _).2⟩
      invFun := fun z => ⟨⟨b.symm ⟨z.1.1, z.2⟩, .inl ⟨(b.symm _).2, (hcore _).1 (by
        rw [b.apply_symm_apply]; exact u'.edge_subset_core z.1.2)⟩⟩, (b.symm _).2⟩
      left_inv := fun z => by ext; simp
      right_inv := fun z => by ext; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let R := u.isClosedEmbedding.isEmbedding.toHomeomorph
  let R' := u'.isClosedEmbedding.isEmbedding.toHomeomorph
  let Φ : range u.band ≃ₜ range u'.band := R.symm.trans ((bandMap g hε).trans R')
  have hΦ : ∀ q (h : u.band q ∈ range u.band), (Φ ⟨u.band q, h⟩ : M') =
      u'.band (g q.1, turn (ε q.1) q.2) := fun q h => by
    show (R' (bandMap g hε (R.symm (R q))) : M') = _
    rw [R.symm_apply_apply]
    rfl
  let C : Set u.edge := Subtype.val ⁻¹' (u.band '' {q | |(q.2 : ℝ)| = 1})
  let C' : Set u'.edge := Subtype.val ⁻¹' (u'.band '' {q | |(q.2 : ℝ)| = 1})
  have hC : ∀ {z : M} (hz : z ∈ u.band '' {q | |(q.2 : ℝ)| = 1}),
      (Φ ⟨z, image_subset_range _ _ hz⟩ : M') ∈ u'.band '' {q | |(q.2 : ℝ)| = 1} := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, by simpa using hq, (hΦ q _).symm⟩
  have hC' : ∀ {z : M'} (hz : z ∈ u'.band '' {q | |(q.2 : ℝ)| = 1}),
      (Φ.symm ⟨z, image_subset_range _ _ hz⟩ : M) ∈ u.band '' {q | |(q.2 : ℝ)| = 1} := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨(g.symm q.1, turn (ε (g.symm q.1)) q.2), by simpa using hq, ?_⟩
    show _ = (R ((bandMap g hε).symm (R'.symm (R' q))) : M)
    rw [R'.symm_apply_apply]
    rfl
  let eB : ↥C ≃ₜ ↥C' :=
    { toFun := fun z => ⟨⟨Φ ⟨z.1.1, image_subset_range _ _ z.2⟩, .inr (hC z.2)⟩, hC z.2⟩
      invFun := fun z =>
        ⟨⟨Φ.symm ⟨z.1.1, image_subset_range _ _ z.2⟩, .inr (hC' z.2)⟩, hC' z.2⟩
      left_inv := fun z => by ext; simp
      right_inv := fun z => by ext; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨b₁, hb₁A, hb₁C⟩ := exists_homeomorph_paste (hA.preimage continuous_subtype_val)
    (hone.preimage continuous_subtype_val)
    (eq_univ_of_forall fun z : u.edge => z.2.imp And.left id)
    (eq_univ_of_forall fun z : u'.edge => z.2.imp And.left id) eA eB
    (fun z ha ⟨q, hq, he⟩ => Subtype.ext <| by
      obtain ⟨z, hz⟩ := z
      obtain rfl : u.band q = z := he
      exact (hb q ha).trans (hΦ q _).symm)
    (fun z ⟨q', hq', he⟩ => by
      obtain ⟨q, hq, rfl⟩ := hband ⟨z.1.1, z.2⟩ q' he.symm
      exact ⟨q, by simpa using hq', hq.symm⟩)
  have hb₁a : ∀ (x : u.edge) (h : (x : M) ∈ A₀), (b₁ x : M') = b ⟨x, h⟩ := fun x h =>
    congrArg Subtype.val (hb₁A ⟨x, h⟩)
  have hb₁q : ∀ q, |(q.2 : ℝ)| = 1 → ∀ h : u.band q ∈ u.edge,
      (b₁ ⟨u.band q, h⟩ : M') = u'.band (g q.1, turn (ε q.1) q.2) := fun q hq h =>
    (congrArg Subtype.val (hb₁C ⟨⟨_, h⟩, q, hq, rfl⟩)).trans (hΦ q _)
  refine ⟨b₁, hb₁a, hb₁q, ?_⟩
  -- the correspondence on the union with the surface
  have hUm : ∀ (z : ↥(A₀ ∪ S)) (h : (z : M) ∉ A₀), (z : M) ∈ S := fun z h => z.2.resolve_left h
  let bUf : ↥(A₀ ∪ S) → M' := fun z =>
    if h : (z : M) ∈ A₀ then b ⟨z, h⟩ else g ⟨z, hUm z h⟩
  have hUA : ∀ (z : ↥(A₀ ∪ S)) (h : (z : M) ∈ A₀), bUf z = b ⟨z, h⟩ := fun z h => dif_pos h
  have hUS : ∀ (z : ↥(A₀ ∪ S)) (h : (z : M) ∈ S), bUf z = g ⟨z, h⟩ := fun z h => by
    by_cases ha : (z : M) ∈ A₀
    · exact (hUA z ha).trans (hbS ⟨z, ha⟩ h)
    · exact dif_neg ha
  have hUc : Continuous bUf := by
    rw [← continuousOn_univ, show (univ : Set ↥(A₀ ∪ S)) = Subtype.val ⁻¹' A₀ ∪ Subtype.val ⁻¹' S
      from (eq_univ_of_forall fun z => z.2).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hA.preimage continuous_subtype_val)
      (hS.preimage continuous_subtype_val) <;> rw [continuousOn_iff_continuous_domRestrict]
    · exact (continuous_subtype_val.comp (b.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun z => z.2))).congr
          fun z => (hUA _ z.2).symm
    · exact (continuous_subtype_val.comp (g.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun z => z.2))).congr
          fun z => (hUS _ z.2).symm
  have hUmem : ∀ z, bUf z ∈ A₀' ∪ S' := fun z => by
    rcases z.2 with h | h
    · exact .inl ((hUA z h).symm ▸ (b _).2)
    · exact .inr ((hUS z h).symm ▸ (g _).2)
  let bU : C(↥(A₀ ∪ S), ↥(A₀' ∪ S')) := ⟨fun z => ⟨bUf z, hUmem z⟩, hUc.subtype_mk _⟩
  let toU : C(A₀, ↥(A₀ ∪ S)) :=
    ⟨inclusion subset_union_left, continuous_inclusion _⟩
  let Θ₀ : BoundaryPathIso ((sub (A₀ ∪ S)).comp toU) (sub (A₀' ∪ S')) (bU.comp toU) :=
    retarget (j' := (sub (A₀' ∪ S'))) (b₂ := bU.comp toU) Θ fun x => hUA (toU x) x.2
  have hex : ∀ z : ↥(A₀ ∪ S), ∃ (a : A₀) (P : Path z (toU a)),
      ((z : M) ∈ A₀ → ∀ t, P t = z) ∧ ((z : M) ∉ A₀ → ∀ t, (P t : M) ∈ S) := fun z => by
    by_cases h : (z : M) ∈ A₀
    · exact ⟨⟨z, h⟩, Path.refl z, fun _ _ => rfl, fun h' => absurd h h'⟩
    · obtain ⟨a, ha, P, hP⟩ := hSA z (hUm z h)
      exact ⟨⟨a, ha⟩, ⟨⟨fun t => ⟨P t, .inr (hP t)⟩, by fun_prop⟩, Subtype.ext P.source,
        Subtype.ext P.target⟩, fun h' => absurd h' h, fun _ => hP⟩
  choose foot ξ hξA hξS using hex
  let Θ₁ : BoundaryPathIso (sub (A₀ ∪ S)) (sub (A₀' ∪ S')) bU :=
    Θ₀.unionSurface ξ fun {x y} α => Θ₀.compat_union hA hS ξ hξA hξS
      (fun a c P hP => by
        let η : Path (a : M) c := P.map continuous_subtype_val
        let η' : Path (b a : M') (b c) := ((P.map bU.continuous).map continuous_subtype_val).cast
          (hUA (toU a) a.2).symm (hUA (toU c) c.2).symm
        show (Θ.toEquiv a c (cls η)).cast (hUA (toU a) a.2) (hUA (toU c) c.2) = _
        rw [hΘg a c η η' fun t => ⟨hP t, hUS (P t) (hP t)⟩]
        exact congrArg cls (Path.ext rfl))
      (fun x ⟨hxA, hxS⟩ => by
        obtain ⟨VM, hVM, hxM, hhM⟩ := hp.exists_isOpen_paths_homotopic (x : M)
        obtain ⟨VM', hVM', hxM', hhM'⟩ := hp'.exists_isOpen_paths_homotopic (bU x : M')
        let O₀ : Set ↥(A₀ ∪ S) := Subtype.val ⁻¹' VM ∩ bU ⁻¹' (Subtype.val ⁻¹' VM')
        have hO₀ : IsOpen O₀ := (hVM.preimage continuous_subtype_val).inter
          ((hVM'.preimage continuous_subtype_val).preimage bU.continuous)
        let toS : C(S, ↥(A₀ ∪ S)) := ⟨inclusion subset_union_right, continuous_inclusion _⟩
        have hoA : IsOpen (pathComponentIn (toU ⁻¹' O₀) ⟨x, hxA⟩) :=
          (hO₀.preimage toU.continuous).pathComponentIn _
        have hoS : IsOpen (pathComponentIn (toS ⁻¹' O₀) ⟨x, hxS⟩) :=
          (hO₀.preimage toS.continuous).pathComponentIn _
        obtain ⟨GA, hGA, hGA'⟩ := isOpen_induced_iff.1 hoA
        obtain ⟨GS, hGS, hGS'⟩ := isOpen_induced_iff.1 hoS
        have hxO : x ∈ O₀ := ⟨hxM, hxM'⟩
        have hxA' : (⟨x, hxA⟩ : A₀) ∈ Subtype.val ⁻¹' GA :=
          hGA' ▸ mem_pathComponentIn_self (show toU ⟨x, hxA⟩ ∈ O₀ from hxO)
        have hxS' : (⟨x, hxS⟩ : S) ∈ Subtype.val ⁻¹' GS :=
          hGS' ▸ mem_pathComponentIn_self (show toS ⟨x, hxS⟩ ∈ O₀ from hxO)
        refine ⟨O₀, O₀ ∩ Subtype.val ⁻¹' (GA ∩ GS),
          (hO₀.inter ((hGA.inter hGS).preimage continuous_subtype_val)).mem_nhds
            ⟨hxO, hxA', hxS'⟩, inter_subset_left, fun y hy hyA => ?_, fun y hy hyS => ?_,
          fun y z η η' hη hη' => ⟨hhM _ _ _ _ (fun t => (hη t).1) fun t => (hη' t).1,
            hhM' _ _ _ _ (fun t => (hη t).2) fun t => (hη' t).2⟩⟩
        · have h : JoinedIn (toU ⁻¹' O₀) ⟨x, hxA⟩ ⟨y, hyA⟩ := hGA'.subset (hy.2.1 : (y : M) ∈ GA)
          obtain ⟨P, hP⟩ := h
          exact ⟨⟨⟨fun t => toU (P t), by fun_prop⟩, by simp [toU], by simp [toU]⟩,
            fun t => ⟨hP t, (P t).2⟩⟩
        · have h : JoinedIn (toS ⁻¹' O₀) ⟨x, hxS⟩ ⟨y, hyS⟩ := hGS'.subset (hy.2.2 : (y : M) ∈ GS)
          obtain ⟨P, hP⟩ := h
          exact ⟨⟨⟨fun t => toS (P t), by fun_prop⟩, by simp [toS], by simp [toS]⟩,
            fun t => ⟨hP t, (P t).2⟩⟩) α
  have hΘ₁ : ∀ (a c : A₀) (γ : Quotient (a : M) c), Θ₁.toEquiv (toU a) (toU c) γ =
      (Θ.toEquiv a c γ).cast (hUA (toU a) a.2) (hUA (toU c) c.2) := by
    intro a c γ
    have hin : ∀ (a : A₀) t, (ξ (toU a) t : M) ∈ A₀ := fun a t => by
      rw [hξA (toU a) a.2 t]; exact a.2
    let α : ∀ a : A₀, Path a (foot (toU a)) := fun a =>
      ⟨⟨fun t => ⟨ξ (toU a) t, hin a t⟩, by fun_prop⟩, Subtype.ext (by simp [toU]),
        Subtype.ext (by simp [toU])⟩
    exact (conj_of_boundary Θ₀ rfl rfl rfl rfl (cls (α a)) (cls (α c))
      (congrArg cls (Path.ext rfl)) (congrArg cls (Path.ext rfl)) (congrArg cls (Path.ext rfl))
      (congrArg cls (Path.ext rfl)) γ).trans (by simp; rfl)
  -- squeezed onto the union
  have hr : ∀ z : u.edge, u.slide squeeze (1, (z : M)) ∈ A₀ ∪ S := fun z => by
    rcases z.2 with ⟨h, -⟩ | ⟨q, hq, he⟩
    · exact .inl (u.slide_mem _ _ h)
    · rw [← he, u.slide_band, moveHeight_squeeze_one hq, u.band_zero]
      exact .inr q.1.2
  let r : C(u.edge, ↥(A₀ ∪ S)) := ⟨fun z => ⟨_, hr z⟩, Continuous.subtype_mk
    (u.continuous_slide_squeeze.comp (continuous_const.prodMk continuous_subtype_val)) _⟩
  have hsame : ∀ (a : A₀) (s : I),
      (b ⟨_, u.slide_mem squeeze s a.2⟩ : M') = u'.slide squeeze (s, (b a : M')) := by
    intro a s
    by_cases h : (a : M) ∈ range u.band
    · obtain ⟨⟨a, ha⟩, q, rfl⟩ := a, h
      simp only [u.slide_band, hb, u'.slide_band, moveHeight_squeeze_turn]
    · have h' : (b a : M') ∉ range u'.band := fun ⟨q', he⟩ => by
        obtain ⟨q, hq, -⟩ := hband a q' he.symm
        exact h ⟨q, hq.symm⟩
      simp only [u.slide_of_notMem _ _ h, u'.slide_of_notMem _ _ h']
  have hend : ∀ z : u.edge, u'.slide squeeze (1, (b₁ z : M')) = bUf (r z) := by
    rintro ⟨z, ⟨hzA, hzc⟩ | ⟨q, hq, rfl⟩⟩
    · rw [hb₁a _ hzA, ← hsame ⟨z, hzA⟩ 1]
      exact (hUA (r ⟨z, .inl ⟨hzA, hzc⟩⟩) (u.slide_mem _ _ hzA)).symm
    · have hq' : |((turn (ε q.1) q.2 : Icc (-2 : ℝ) 2) : ℝ)| = 1 := by simpa using hq
      have he : (r ⟨u.band q, .inr ⟨q, hq, rfl⟩⟩ : M) = q.1 := by
        show u.slide squeeze (1, u.band q) = q.1
        rw [u.slide_band, moveHeight_squeeze_one hq, u.band_zero]
      refine (congrArg (fun w => u'.slide squeeze (1, w)) (hb₁q q hq _)).trans ?_
      rw [u'.slide_band, moveHeight_squeeze_one hq', u'.band_zero, hUS _ (he ▸ q.1.2)]
      exact congrArg (fun w => (g w : M')) (Subtype.ext he.symm)
  let F : ContinuousMap.Homotopy (sub u.edge) ((sub (A₀ ∪ S)).comp r) :=
    { toFun := fun w => u.slide squeeze (w.1, (w.2 : M))
      continuous_toFun := u.continuous_slide_squeeze.comp (by fun_prop)
      map_zero_left := fun z => u.slide_zero _ _
      map_one_left := fun z => rfl }
  let F' : ContinuousMap.Homotopy ((sub u'.edge).comp (b₁ : C(u.edge, u'.edge)))
      ((sub (A₀' ∪ S')).comp (bU.comp r)) :=
    { toFun := fun w => u'.slide squeeze (w.1, (b₁ w.2 : M'))
      continuous_toFun := u'.continuous_slide_squeeze.comp (by fun_prop)
      map_zero_left := fun z => u'.slide_zero _ _
      map_one_left := fun z => hend z }
  let Θ₂ := Θ₁.pullback (j := (sub u.edge)) (j' := (sub u'.edge)) (b₂ := (b₁ : C(_, _))) r F F'
  have hΘ₂ : ∀ (x y : u.edge) (hx : (x : M) ∈ A₀) (hy : (y : M) ∈ A₀)
      (γ : Quotient (x : M) y), Θ₂.toEquiv x y γ =
        (Θ.toEquiv ⟨x, hx⟩ ⟨y, hy⟩ γ).cast (hb₁a x hx) (hb₁a y hy) := by
    intro x y hx hy γ
    let α : ∀ (z : u.edge) (h : (z : M) ∈ A₀), Path (toU ⟨z, h⟩) (r z) := fun z h =>
      ⟨⟨fun t => toU ⟨_, u.slide_mem squeeze t h⟩, toU.continuous.comp (Continuous.subtype_mk
          (u.continuous_slide_squeeze.comp (continuous_id.prodMk continuous_const)) _)⟩,
        Subtype.ext (u.slide_zero _ _), Subtype.ext rfl⟩
    have hα : ∀ (z : u.edge) (h : (z : M) ∈ A₀) t,
        (bUf (α z h t) : M') = u'.slide squeeze (t, (b₁ z : M')) := fun z h t => by
      rw [hb₁a z h, ← hsame ⟨z, h⟩ t]
      exact hUA _ _
    exact (conj_of_boundary Θ₁ (a := toU ⟨x, hx⟩) (c := toU ⟨y, hy⟩) rfl rfl
      ((hb₁a x hx).trans (hUA (toU ⟨x, hx⟩) hx).symm)
      ((hb₁a y hy).trans (hUA (toU ⟨y, hy⟩) hy).symm) (cls (α x hx))
      (cls (α y hy)) (congrArg cls (Path.ext rfl)) (congrArg cls (Path.ext rfl))
      (congrArg cls (Path.ext (funext fun t => (hα x hx t).symm)))
      (congrArg cls (Path.ext (funext fun t => (hα y hy t).symm))) γ).trans (by
        simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
        rw [hΘ₁]
        simp)
  -- classes off the surfaces between boundary points correspond
  have hoff : ∀ (a c : A₀), (a : M) ∉ S → (c : M) ∉ S → ∀ γ : Quotient (a : M) c,
      (OffClass S γ ↔ OffClass S' (Θ.toEquiv a c γ)) := by
    intro a c ha hc γ
    let q : Quotient (a₀ : M) a := cls (PathConnectedSpace.somePath _ _)
    have h1 := hclass ⟨a, ha⟩ ⟨c, hc⟩ q γ
    have h2 := hclass' ⟨b a, fun h => ha (hmemS a h)⟩ ⟨b c, fun h => hc (hmemS c h)⟩
      (Θ.toEquiv a₀ a q) (Θ.toEquiv a c γ)
    erw [exists_map_subtype_eq_iff (P := Sᶜ)] at h1
    erw [exists_map_subtype_eq_iff (P := S'ᶜ)] at h2
    refine h1.trans (Iff.trans ?_ h2.symm)
    rw [← Θ.map_trans, hlab c hc, hlab a ha]
  have hjoin : ∀ z : u.edge, ∃ w : u.edge, (w : M) ∈ A₀ ∧ Nonempty (Path z w) := by
    rintro ⟨z, ⟨hzA, hzc⟩ | ⟨q, hq, rfl⟩⟩
    · exact ⟨_, hzA, ⟨Path.refl _⟩⟩
    · obtain ⟨a, ha, P, hP⟩ := hSA q.1 q.1.2
      have hE : ∀ t, u.band (⟨P t, hP t⟩, q.2) ∈ u.edge := fun t =>
        .inr ⟨(⟨P t, hP t⟩, q.2), hq, rfl⟩
      have haS : a ∈ S := by simpa using hP 1
      refine ⟨⟨u.band (⟨a, haS⟩, q.2), .inr ⟨(⟨a, haS⟩, q.2), hq, rfl⟩⟩, (u.band_mem_iff _).2 ha,
        ⟨⟨⟨fun t => ⟨_, hE t⟩, Continuous.subtype_mk (u.isClosedEmbedding.continuous.comp
          ((P.continuous.subtype_mk _).prodMk continuous_const)) _⟩, ?_, ?_⟩⟩⟩
      · exact Subtype.ext (congrArg (fun w => u.band (w, q.2)) (Subtype.ext P.source))
      · exact Subtype.ext (congrArg (fun w => u.band (w, q.2)) (Subtype.ext P.target))
  have hrange : ∀ (x y : u.edge) (γ : Quotient (x : M) y),
      OffClass S γ ↔ OffClass S' (Θ₂.toEquiv x y γ) := by
    intro x y γ
    obtain ⟨x₁, hx₁, ⟨P⟩⟩ := hjoin x
    obtain ⟨y₁, hy₁, ⟨Q⟩⟩ := hjoin y
    have hin : ∀ {z w : u.edge} (P : Path z w), OffClass S ((cls P).map (sub u.edge)) :=
      fun {z w} P => ⟨P.map continuous_subtype_val,
        fun t => u.core_subset_compl (u.edge_subset_core (P t).2), rfl⟩
    have hin' : ∀ {z w : u.edge} (P : Path z w),
        OffClass S' (((cls P).map (b₁ : C(u.edge, u'.edge))).map (sub u'.edge)) :=
      fun {z w} P => ⟨(P.map b₁.continuous).map continuous_subtype_val,
        fun t => u'.core_subset_compl (u'.edge_subset_core (b₁ (P t)).2), rfl⟩
    have hconj : Θ₂.toEquiv x₁ y₁
        (conjClassEquiv ((cls P).map (sub u.edge)) ((cls Q).map (sub u.edge)) γ) =
        conjClassEquiv (((cls P).map (b₁ : C(u.edge, u'.edge))).map (sub u'.edge))
          (((cls Q).map (b₁ : C(u.edge, u'.edge))).map (sub u'.edge)) (Θ₂.toEquiv x y γ) := by
      show Θ₂.toEquiv x₁ y₁ (((cls P).map (sub u.edge)).symm.trans
          (γ.trans ((cls Q).map (sub u.edge)))) = _
      rw [Θ₂.map_trans x₁ x y₁, Θ₂.map_trans x y y₁, ← map_symm'', Θ₂.map_boundary,
        Θ₂.map_boundary, map_symm'', map_symm'']
      rfl
    rw [← offClass_conj (hin P) (hin Q) γ, ← offClass_conj (hin' P) (hin' Q) (Θ₂.toEquiv x y γ),
      ← hconj, hΘ₂ x₁ y₁ hx₁ hy₁, offClass_cast]
    exact hoff ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ (u.core_subset_compl (u.edge_subset_core x₁.2))
      (u.core_subset_compl (u.edge_subset_core y₁.2)) _
  let Θc := BoundaryPathIso.restrict (k := (sub u.core)) (k' := (sub u'.core))
    (j := ContinuousMap.inclusion u.edge_subset_core)
    (j' := ContinuousMap.inclusion u'.edge_subset_core) Θ₂ (fun x y => hinj _ _)
    (fun x y => hinj' _ _) fun x y γ =>
      ((exists_core_class_iff u _ _ γ).trans (hrange x y γ)).trans
        (exists_core_class_iff u' ⟨b₁ x, u'.edge_subset_core (b₁ x).2⟩
          ⟨b₁ y, u'.edge_subset_core (b₁ y).2⟩ (Θ₂.toEquiv x y γ)).symm
  refine ⟨Θ₂, Θc, fun x y hx hy p q q₂ hq hq₂ => ?_, fun x y p q hq => ?_⟩
  · rw [hΘ₂ x y hx hy, hq, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg cls (Path.ext (funext fun t => (hq₂ t).symm))
  · have h := congrArg (fun r => r.map (sub u'.core)) hq
    exact (Equiv.apply_ofInjective_symm (hinj' _ _) _).symm.trans h

end SurfaceBand

end Canon

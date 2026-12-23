/-
The total spaces of glued families of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Composites
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.ThinStrip
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Fibre
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Maps
import Canon.Lemmas.StatementNotions.OpenModuli.SurfaceOrientation
import Canon.Lemmas.StatementNotions.OpenModuli.Unions

/-!
# Total spaces of families of surfaces

The total space of a family of surfaces with its outgoing collars is a pair of spaces.  If the
surfaces consist of two pieces, this pair is glued from those of the pieces, and its cohomology does
not change under pullback.

## Main statements

* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.isPairGluing`
* `StatementNotions.OpenModuli.SurfaceFamily.IsUnion.isPairGluing`
* `StatementNotions.OpenModuli.SurfaceFamily.isQuis_comapMap`
-/

open ChainFactorization Set Topology Function DetCohomology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

instance (n : ℕ) : ContractibleSpace (ExtendedSimplex n) :=
  (ExtendedSimplex.chart n).contractibleSpace

instance : SimplyConnectedSpace halfAnnulus := by
  have h := isSimplyConnected_between le_rfl (by norm_num : (1 : ℝ) < 8) le_rfl
  rw [show between 1 8 = univ from eq_univ_of_forall fun z => z.2] at h
  exact (Homeomorph.Set.univ halfAnnulus).toHomotopyEquiv.simplyConnectedSpace_iff.1 h

section Total

variable {n : ℕ} {M N P : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  {f : ExtendedSimplex n → M → N}

/-- The map of total spaces of a family of embeddings. -/
def totalMap (hf : IsEmbeddingFamily f) : C(ExtendedSimplex n × M, ExtendedSimplex n × N) :=
  ⟨fun q => (q.1, f q.1 q.2), hf.isLocalDiffeomorph.contMDiff.continuous⟩

@[simp] theorem totalMap_apply (hf : IsEmbeddingFamily f) (q : ExtendedSimplex n × M) :
    totalMap hf q = (q.1, f q.1 q.2) := rfl

theorem isOpenEmbedding_totalMap (hf : IsEmbeddingFamily f) : IsOpenEmbedding (totalMap hf) := by
  refine .of_continuous_injective_isOpenMap (totalMap hf).continuous ?_
    hf.isLocalDiffeomorph.isOpenMap
  rintro ⟨b, x⟩ ⟨b', x'⟩ h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  exact congrArg (Prod.mk b) (hf.injective b h)

end Total

namespace SurfaceFamily

variable {L : Type u} {α α' β β' γ : OpenClosedBoundary L} {m n : ℕ}

/-- The outgoing collars in the total space. -/
def outgoingMap (X : SurfaceFamily α β n) (k : Fin β.numOpen) :
    C(ExtendedSimplex n × halfAnnulus, ExtendedSimplex n × X.carrier) :=
  totalMap (X.isCollar_outgoing k).isEmbeddingFamily

/-- The incoming collars in the total space. -/
def incomingMap (X : SurfaceFamily α β n) (k : Fin α.numOpen) :
    C(ExtendedSimplex n × halfAnnulus, ExtendedSimplex n × X.carrier) :=
  totalMap (X.isCollar_incoming k).isEmbeddingFamily

theorem outgoingMap_ne (X : SurfaceFamily α β n) (k l : Fin β.numOpen) (hkl : k ≠ l)
    (p q : ExtendedSimplex n × halfAnnulus) : X.outgoingMap k p ≠ X.outgoingMap l q := fun h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  rw [h₁] at h₂
  exact X.outgoing_ne k l hkl _ _ _ h₂

theorem incomingMap_ne (X : SurfaceFamily α β n) (k l : Fin α.numOpen) (hkl : k ≠ l)
    (p q : ExtendedSimplex n × halfAnnulus) : X.incomingMap k p ≠ X.incomingMap l q := fun h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  rw [h₁] at h₂
  exact X.incoming_ne k l hkl _ _ _ h₂

theorem mem_outgoingPart (X : SurfaceFamily α β n) (q : ExtendedSimplex n × X.carrier) :
    q ∈ X.outgoingPart ↔ ∃ k p, X.outgoingMap k p = q :=
  ⟨fun ⟨k, z, h⟩ => ⟨k, (q.1, z), Prod.ext rfl h⟩, fun ⟨k, p, h⟩ => ⟨k, p.2, h ▸ rfl⟩⟩

theorem isOpen_outgoingPart (X : SurfaceFamily α β n) : IsOpen X.outgoingPart := by
  have h : X.outgoingPart = ⋃ k, range (X.outgoingMap k) := ext fun q => by
    simp [mem_outgoingPart]
  rw [h]
  exact isOpen_iUnion fun k => (isOpenEmbedding_totalMap _).isOpen_range

/-- The pair of a composite is glued from those of the pieces. -/
theorem IsComposite.isPairGluing {X : SurfaceFamily α β n} {Y : SurfaceFamily β γ n}
    {Z : SurfaceFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsComposite X Y Z i j) :
    IsPairGluing X.outgoingPart Y.outgoingPart Z.outgoingPart
      (totalMap h.left.isSmoothEmbedding.isEmbeddingFamily)
      (totalMap h.right.isSmoothEmbedding.isEmbeddingFamily) := by
  set f := totalMap h.left.isSmoothEmbedding.isEmbeddingFamily
  set g := totalMap h.right.isSmoothEmbedding.isEmbeddingFamily
  have hg : IsOpenEmbedding g := isOpenEmbedding_totalMap _
  have hout : ∀ q, g q ∈ Z.outgoingPart ↔ q ∈ Y.outgoingPart := by
    rintro ⟨b, y⟩
    refine exists_congr fun k => exists_congr fun z => ?_
    change Z.outgoing k b z = j b y ↔ _
    rw [h.outgoing, (h.right.injective b).eq_iff]
  have hrange : ∀ q, q ∈ Z.outgoingPart → q ∈ range g := by
    rintro ⟨b, z⟩ ⟨k, w, hw⟩
    exact ⟨(b, Y.outgoing k b w), Prod.ext rfl ((h.outgoing k b w).symm.trans hw)⟩
  refine ⟨isOpenEmbedding_totalMap _, hg, ?_, Z.isOpen_outgoingPart, ?_, fun q => (hout q).symm,
    fun c => ?_⟩
  · rintro ⟨b, z⟩
    rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact .inl ⟨(b, x), rfl⟩
    · exact .inr ⟨(b, y), rfl⟩
  · rintro ⟨b, x⟩
    constructor
    · rintro ⟨k, z, hz⟩
      obtain rfl : X.outgoing k b z = x := hz
      exact .inr ⟨(b, Y.incoming k b z), Prod.ext rfl (h.glue k b z).symm⟩
    · intro hx
      obtain ⟨⟨b', y⟩, hy⟩ := hx.elim (hrange _) id
      obtain ⟨rfl, hy⟩ := Prod.mk.inj hy
      obtain ⟨k, z, hz, -⟩ := (h.eq_iff b' x y).1 hy.symm
      exact ⟨k, z, hz⟩
  · have : SimplyConnectedSpace (ExtendedSimplex n × halfAnnulus) := SimplyConnectedSpace.prod
    obtain ⟨e, -, he⟩ := c.2.exists_primitive_iUnion (a := Y.incomingMap)
      (fun k => isOpenEmbedding_totalMap _) Y.incomingMap_ne (Classical.arbitrary _)
    have key : ∀ {x y x' y'} (p : Path x y) (q : Path x' y'), (∀ t, f (p t) = g (q t)) →
        extend g e 0 (f y) - extend g e 0 (f x) = c.1 _ _ q := by
      intro x y x' y' p q hpq
      have h₀ := hpq 0
      have h₁ := hpq 1
      rw [p.source, q.source] at h₀
      rw [p.target, q.target] at h₁
      rw [h₀, h₁, hg.injective.extend_apply, hg.injective.extend_apply]
      refine (he q fun t => ?_).symm
      obtain ⟨hb, ht⟩ := Prod.mk.inj (hpq t)
      rw [hb] at ht
      obtain ⟨k, z, -, hz⟩ := (h.eq_iff _ _ _).1 ht
      exact ⟨k, ((q t).1, z), Prod.ext rfl hz⟩
    refine exists_cocycle_of_primitive (fun x => extend g e 0 (f x)) key fun {x y} p hp => ?_
    let q := liftPath hg (p.map f.continuous) fun t => hrange _ (hp t)
    have hq := key p q fun t => (apply_liftPath hg (p.map f.continuous) _ t).symm
    rw [c.2.eq_zero q fun t => (hout _).1 (by
      rw [apply_liftPath hg (p.map f.continuous) _ t]
      exact hp t)] at hq
    exact (sub_eq_zero.1 hq).symm

/-- The pair of a disjoint union is glued from those of the summands, the second one first. -/
theorem IsUnion.isPairGluing {X : SurfaceFamily α α' n} {Y : SurfaceFamily β β' n}
    {Z : SurfaceFamily (α.union β) (α'.union β') n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsUnion X Y Z i j) :
    IsPairGluing Y.outgoingPart X.outgoingPart Z.outgoingPart
      (totalMap h.right.isSmoothEmbedding.isEmbeddingFamily)
      (totalMap h.left.isSmoothEmbedding.isEmbeddingFamily) := by
  have hne : ∀ p q, totalMap h.right.isSmoothEmbedding.isEmbeddingFamily p ≠
      totalMap h.left.isSmoothEmbedding.isEmbeddingFamily q := by
    rintro ⟨b, y⟩ ⟨b', x⟩ hxy
    obtain ⟨rfl, hxy⟩ := Prod.mk.inj hxy
    exact h.ne b x y hxy.symm
  refine ⟨isOpenEmbedding_totalMap _, isOpenEmbedding_totalMap _, ?_, Z.isOpen_outgoingPart, ?_, ?_,
    fun c => ⟨0, fun p q hpq => (hne _ _ (hpq 0)).elim⟩⟩
  · rintro ⟨b, z⟩
    rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact .inr ⟨(b, x), rfl⟩
    · exact .inl ⟨(b, y), rfl⟩
  · rintro ⟨b, y⟩
    constructor
    · rintro ⟨k, z, hz⟩
      obtain rfl : Y.outgoing k b z = y := hz
      exact .inl ⟨Fin.natAdd _ k, z, h.outgoing_right k b z⟩
    · rintro (⟨k, z, hz⟩ | ⟨q, hq⟩)
      · obtain ⟨l, -, hl⟩ := h.outgoing_eq_right_iff.1 hz
        exact ⟨l, z, hl⟩
      · exact (hne _ _ hq.symm).elim
  · rintro ⟨b, x⟩
    constructor
    · rintro ⟨k, z, hz⟩
      obtain rfl : X.outgoing k b z = x := hz
      exact ⟨Fin.castAdd _ k, z, h.outgoing_left k b z⟩
    · rintro ⟨k, z, hz⟩
      obtain ⟨l, -, hl⟩ := h.outgoing_eq_left_iff.1 hz
      exact ⟨l, z, hl⟩

/-- The outgoing part of a member of a family. -/
def outgoingFibre (X : SurfaceFamily α β n) (b : ExtendedSimplex n) : Set X.carrier :=
  {x | (b, x) ∈ X.outgoingPart}

/-- The cohomology of a family is that of its members. -/
theorem isQuis_fibreMap (X : SurfaceFamily α β n) (b : ExtendedSimplex n) :
    (relRestrict (fibreMap b) (fun _ h => h : MapsTo (fibreMap b) (X.outgoingFibre b)
      X.outgoingPart)).IsQuis :=
  isQuis_relRestrict_fibre (a := X.outgoingMap) (fun _ => isOpenEmbedding_totalMap _)
    (fun _ _ => rfl) X.outgoingMap_ne b X.mem_outgoingPart (fun _ => Iff.rfl) _

variable (θ : Fin (m + 1) → Fin (n + 1))

/-- The map of total spaces from a pullback. -/
def comapMap (X : SurfaceFamily α β n) :
    C(ExtendedSimplex m × (X.comap θ).carrier, ExtendedSimplex n × X.carrier) :=
  ⟨fun q => (ExtendedSimplex.map θ q.1, q.2), ((contMDiff_simplexMap θ).continuous.comp
    continuous_fst).prodMk continuous_snd⟩

theorem mapsTo_comapMap (X : SurfaceFamily α β n) :
    MapsTo (X.comapMap θ) (X.comap θ).outgoingPart X.outgoingPart := fun _ h => h

/-- The cohomology of a family does not change under pullback. -/
theorem isQuis_comapMap (X : SurfaceFamily α β n) :
    (relRestrict (X.comapMap θ) (X.mapsTo_comapMap θ)).IsQuis := by
  let b : ExtendedSimplex m := Classical.arbitrary _
  exact isQuis_of_comp (ψ := relRestrict (fibreMap b)
    (fun _ h => h : MapsTo (fibreMap b) ((X.comap θ).outgoingFibre b) (X.comap θ).outgoingPart))
    (X.isQuis_fibreMap (ExtendedSimplex.map θ b)) ((X.comap θ).isQuis_fibreMap b)

/-- The pullback of orientations. -/
def comapOrientation {X : SurfaceFamily α β n} (o : X.Orientation) : (X.comap θ).Orientation :=
  o.map (X.isQuis_comapMap θ)

end SurfaceFamily

end StatementNotions.OpenModuli

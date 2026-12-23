import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxes
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# The parts of a family of bordisms over boxes

Boxes over a family of grids cut a family of bordisms into pieces, one for each box and each
label; for a map of pointed labels the parts with one image are united first. The pieces are open
in the family, so they are families of submanifolds and inherit its framing.
-/

open CategoryTheory Opposite Set

namespace Canon

namespace SegalGamma

/-- A pair goes to a pair under a smash product of maps exactly when both entries do. -/
theorem smashMap_eq_some_iff {p q : SegalGamma × SegalGamma} (f : p ⟶ q)
    (i : Fin (p.1.card * p.2.card)) (j : Fin (q.1.card * q.2.card)) :
    (smash.map f).toFun i = some j ↔
      f.1.toFun (finProdFinEquiv.symm i).1 = some (finProdFinEquiv.symm j).1 ∧
        f.2.toFun (finProdFinEquiv.symm i).2 = some (finProdFinEquiv.symm j).2 := by
  show ((f.1.toFun _).bind fun x ↦ (f.2.toFun _).map fun y ↦ finProdFinEquiv (x, y)) = some j ↔ _
  rcases f.1.toFun (finProdFinEquiv.symm i).1 with - | x
  · simp
  rcases f.2.toFun (finProdFinEquiv.symm i).2 with - | y
  · simp
  simp only [Option.bind_some, Option.map_some, Option.some.injEq]
  rw [← Equiv.eq_symm_apply, Prod.ext_iff]

end SegalGamma

namespace Bordism

variable {n : ℕ}

/-- The open pullback of a family lies in as many coordinates and is a family of submanifolds. -/
theorem IsOpenPullback.chart {a b : SimplexCategory} {f : a ⟶ b} {T' : Set (Point n a.len)}
    {T : Set (Point n b.len)} (h : IsOpenPullback f T' T) {N : ℕ}
    (hN : ∀ p ∈ T, ∀ j, N ≤ j → p.1.1 j = 0)
    (hT : IsFibrewiseSubmanifold n (inclPoint N ⁻¹' T)) :
    (∀ p ∈ T', ∀ j, N ≤ j → p.1.1 j = 0) ∧ IsFibrewiseSubmanifold n (inclPoint N ⁻¹' T') := by
  refine ⟨fun p hp ↦ hN (p.1, TopologicalSimplex.map f p.2) (h p hp).1,
    IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_⟩
  obtain ⟨hT', hev⟩ := h _ hq
  obtain ⟨W, hWS, hW, hqW⟩ :=
    mem_nhds_iff.1 ((continuous_inclPoint N).continuousAt.eventually hev)
  exact ⟨_, W, hT.preimage (TopologicalSimplex.map f).continuous, hT', hW, hqW,
    fun x hx ↦ hWS hx⟩

/-- Framings pulled back twice are pulled back once. -/
theorem Framing.pull_pull {a b c : SimplexCategory} {f : a ⟶ b} {g : c ⟶ a} {e : c ⟶ b}
    {T : Set (Point n b.len)} {T' : Set (Point n a.len)} {T'' : Set (Point n c.len)}
    (φ : Framing T) (h : IsOpenPullback f T' T) (h' : IsOpenPullback g T'' T')
    (h'' : IsOpenPullback e T'' T) (he : g ≫ f = e) : (φ.pull h).pull h' = φ.pull h'' := by
  subst he
  exact Framing.ext (funext fun p ↦ congrArg φ.vec (IsOpenPullback.toBase_comp h h' p))

/-- Framings of equal families with equal vectors are equal. -/
theorem Framing.heq_of_vec_eq {a : SimplexCategory} {S S' : Set (Point n a.len)}
    {φ : Framing S} {ψ : Framing S'} (hS : S = S')
    (h : ∀ p (hp : p ∈ S) (hp' : p ∈ S'), φ.vec ⟨p, hp⟩ = ψ.vec ⟨p, hp'⟩) : HEq φ ψ := by
  subst hS
  exact heq_of_eq (Framing.ext (funext fun p ↦ h p.1 p.2 p.2))

/-- Pullbacks of a framing to equal families along equal maps are equal. -/
theorem Framing.pull_heq {a b : SimplexCategory} {f : a ⟶ b} {T : Set (Point n b.len)}
    {S S' : Set (Point n a.len)} (φ : Framing T) (h : IsOpenPullback f S T)
    (h' : IsOpenPullback f S' T) (hS : S = S') : HEq (φ.pull h) (φ.pull h') := by
  subst hS
  rfl

namespace FamilyBoxes

variable {m m' : ℕ} {k k' : MultiSimplex n} {a a' : SimplexCategory} {Y Y' : SegalGamma}
  (σ : BordismFamily n m (fun i ↦ (k i).len) a.len)

/-- The piece of a family of bordisms at a label and a box: the points over the box lying, over
the parameters of the family, in a part whose label goes to the given one. -/
def member (f : SegalGamma.mk m ⟶ Y) (X : FamilyBoxes k σ.intervals)
    (β : Fin (Y.card * ∏ i, (X.index i).len)) : Set (Point n X.base.len) :=
  {p | timeParam p ∈ X.box (finProdFinEquiv.symm β).2 ∧
    ∃ γ, f.toFun γ = some (finProdFinEquiv.symm β).1 ∧
      (p.1, TopologicalSimplex.map X.toParam p.2) ∈ σ.part γ}

variable {σ}

theorem eventually_unique_part {f : SegalGamma.mk m ⟶ Y} {X : FamilyBoxes k σ.intervals}
    {β : Fin (Y.card * ∏ i, (X.index i).len)} {p : Point n X.base.len}
    (hp : p ∈ member σ f X β) :
    ∃ γ, f.toFun γ = some (finProdFinEquiv.symm β).1 ∧
      ∀ᶠ q in nhds p, timeParam q ∈ X.box (finProdFinEquiv.symm β).2 ∧
        ∀ δ, (q.1, TopologicalSimplex.map X.toParam q.2) ∈ σ.part δ → δ = γ := by
  obtain ⟨hbox, γ, hf, hγ⟩ := hp
  refine ⟨γ, hf, ?_⟩
  filter_upwards [((X.isOpen_box _).preimage continuous_timeParam).mem_nhds hbox,
    IsBordismFamily.eventually_eq_or_notMem σ.isBordismFamily σ.disjoint X.toParam hγ
      ((σ.isBordismFamily γ).mem_box _ hγ)] with q hq hall
  exact ⟨hq, fun δ hδ ↦ (hall δ).resolve_right (not_not_intro hδ)⟩

variable (σ)

/-- A piece is open in the pullback of the whole family. -/
theorem isOpenPullback_member (f : SegalGamma.mk m ⟶ Y) (X : FamilyBoxes k σ.intervals)
    (β : Fin (Y.card * ∏ i, (X.index i).len)) :
    IsOpenPullback X.toParam (member σ f X β) σ.total := by
  intro p hp
  refine ⟨let ⟨γ, _, hγ⟩ := hp.2; mem_iUnion.2 ⟨γ, hγ⟩, ?_⟩
  obtain ⟨γ, hf, hev⟩ := eventually_unique_part hp
  filter_upwards [hev] with q hq
  refine ⟨fun h ↦ let ⟨δ, _, hδ⟩ := h.2; mem_iUnion.2 ⟨δ, hδ⟩, fun h ↦ ?_⟩
  obtain ⟨δ, hδ⟩ := mem_iUnion.1 h
  exact ⟨hq.1, γ, hf, hq.2 δ hδ ▸ hδ⟩

/-- A piece is open in the pullback of the piece to which a map of labels and of boxes sends
it. -/
theorem isOpenPullback_member_of_hom {f : SegalGamma.mk m ⟶ Y} {f' : SegalGamma.mk m ⟶ Y'}
    {r : Y ⟶ Y'} (hr : f ≫ r = f') {X X' : FamilyBoxes k σ.intervals} (u : X ⟶ X')
    {β : Fin (Y.card * ∏ i, (X.index i).len)} {β' : Fin (Y'.card * ∏ i, (X'.index i).len)}
    (hc : r.toFun (finProdFinEquiv.symm β).1 = some (finProdFinEquiv.symm β').1)
    (hb : (SegalGamma.ofSimplicesHom u.index).toFun (finProdFinEquiv.symm β).2 =
      some (finProdFinEquiv.symm β').2) :
    IsOpenPullback u.base (member σ f X β) (member σ f' X' β') := by
  have key : ∀ q : Point n X.base.len, timeParam q ∈ X.box (finProdFinEquiv.symm β).2 →
      timeParam (q.1, TopologicalSimplex.map u.base q.2) ∈
        X'.box (finProdFinEquiv.symm β').2 :=
    fun q hq ↦ by exact mapsTo_box_of_hom u hb (x := timeParam q) hq
  have hmap : ∀ s, TopologicalSimplex.map X'.toParam (TopologicalSimplex.map u.base s) =
      TopologicalSimplex.map X.toParam s := fun s ↦ by
    rw [← u.base_comp, TopologicalSimplex.map_comp, ContinuousMap.comp_apply]
  have hf : ∀ γ, f.toFun γ = some (finProdFinEquiv.symm β).1 →
      f'.toFun γ = some (finProdFinEquiv.symm β').1 := fun γ h ↦ by
    subst hr
    show (f.toFun γ).bind r.toFun = _
    rw [h]
    exact hc
  intro p hp
  refine ⟨⟨key p hp.1, ?_⟩, ?_⟩
  · obtain ⟨γ, h, hγ⟩ := hp.2
    exact ⟨γ, hf γ h, by rw [hmap]; exact hγ⟩
  obtain ⟨γ, h, hev⟩ := eventually_unique_part hp
  filter_upwards [hev] with q hq
  constructor
  · rintro ⟨hb', δ, hd, hδ⟩
    exact ⟨key q hb', δ, hf δ hd, by rw [hmap]; exact hδ⟩
  · rintro ⟨-, δ, -, hδ⟩
    rw [hmap] at hδ
    exact ⟨hq.1, γ, h, hq.2 δ hδ ▸ hδ⟩

/-- The pieces of one family of boxes are disjoint. -/
theorem disjoint_member (f : SegalGamma.mk m ⟶ Y) (X : FamilyBoxes k σ.intervals)
    {β β' : Fin (Y.card * ∏ i, (X.index i).len)} (h : β ≠ β') :
    Disjoint (member σ f X β) (member σ f X β') := by
  refine Set.disjoint_left.2 fun p ⟨hb, γ, hf, hγ⟩ ⟨hb', γ', hf', hγ'⟩ ↦ ?_
  rcases eq_or_ne γ γ' with rfl | hne
  · refine h (finProdFinEquiv.symm.injective (Prod.ext ?_ ?_))
    · exact Option.some_injective _ (hf.symm.trans hf')
    · by_contra hne
      exact Set.disjoint_left.1 (X.disjoint_box hne) hb hb'
  · exact Set.disjoint_left.1 (σ.disjoint hne) hγ hγ'

/-- The pieces are families of submanifolds of one finite-dimensional space. -/
theorem exists_chart_member :
    ∃ N : ℕ, ∀ {Y : SegalGamma} (f : SegalGamma.mk m ⟶ Y) (X : FamilyBoxes k σ.intervals)
      (β : Fin (Y.card * ∏ i, (X.index i).len)),
      (∀ p ∈ member σ f X β, ∀ j, N ≤ j → p.1.1 j = 0) ∧
        IsFibrewiseSubmanifold n (inclPoint N ⁻¹' member σ f X β) := by
  obtain ⟨N, hN, hT⟩ := σ.isBordismFamily_total.exists_chart
  exact ⟨N, fun f X β ↦ (isOpenPullback_member σ f X β).chart hN hT⟩

/-- The pieces of a reindexed family are pieces of the family at the transported boxes. -/
theorem member_reindex (φ : SegalGamma.mk m ⟶ SegalGamma.mk m') (g : k' ⟶ k) (δ : a' ⟶ a)
    (f : SegalGamma.mk m' ⟶ Y)
    (X : FamilyBoxes k' (σ.reindex φ.toFun (fun i ↦ (g i).toOrderHom) δ).intervals)
    (β : Fin (Y.card * ∏ i, (X.index i).len)) :
    member (σ.reindex φ.toFun (fun i ↦ (g i).toOrderHom) δ) f X β =
      member σ (φ ≫ f) ((transport g δ rfl).obj X) β := by
  ext p
  constructor
  · rintro ⟨hb, γ', hγ', -, γ, hγ, hp⟩
    refine ⟨hb, γ, ?_, ?_⟩
    · show (φ.toFun γ).bind f.toFun = _
      rw [hγ]
      exact hγ'
    · show (p.1, TopologicalSimplex.map (X.toParam ≫ δ) p.2) ∈ σ.part γ
      rw [TopologicalSimplex.map_comp, ContinuousMap.comp_apply]
      exact hp
  · rintro ⟨hb, γ, hγ, hp⟩
    obtain ⟨γ', h₁, h₂⟩ := Option.bind_eq_some_iff.1 hγ
    refine ⟨hb, γ', h₂, by exact X.mapsTo_box _ (x := timeParam p) hb, γ, h₁, ?_⟩
    change (p.1, TopologicalSimplex.map (X.toParam ≫ δ) p.2) ∈ σ.part γ at hp
    rw [TopologicalSimplex.map_comp, ContinuousMap.comp_apply] at hp
    exact hp

variable {σ}

/-- The framing of a piece, restricted from that of the family. -/
noncomputable def memberFraming (φ : Framing (a := a) σ.total) (f : SegalGamma.mk m ⟶ Y)
    (X : FamilyBoxes k σ.intervals) (β : Fin (Y.card * ∏ i, (X.index i).len)) :
    Framing (member σ f X β) :=
  φ.pull (isOpenPullback_member σ f X β)

/-- The framings of pieces restrict to each other. -/
theorem memberFraming_pull (φ : Framing (a := a) σ.total) {f : SegalGamma.mk m ⟶ Y}
    {f' : SegalGamma.mk m ⟶ Y'} {X X' : FamilyBoxes k σ.intervals} (u : X ⟶ X')
    {β : Fin (Y.card * ∏ i, (X.index i).len)} {β' : Fin (Y'.card * ∏ i, (X'.index i).len)}
    (h : IsOpenPullback u.base (member σ f X β) (member σ f' X' β')) :
    (memberFraming φ f' X' β').pull h = memberFraming φ f X β :=
  φ.pull_pull _ h _ u.base_comp

/-- The framings of the pieces of a reindexed family are those of the pieces of the family. -/
theorem memberFraming_reindex (φ : Framing (a := a) σ.total)
    (ψ : SegalGamma.mk m ⟶ SegalGamma.mk m') (g : k' ⟶ k) (δ : a' ⟶ a)
    (f : SegalGamma.mk m' ⟶ Y)
    (X : FamilyBoxes k' (σ.reindex ψ.toFun (fun i ↦ (g i).toOrderHom) δ).intervals)
    (β : Fin (Y.card * ∏ i, (X.index i).len)) :
    HEq (memberFraming (φ.pull (σ.isOpenPullback_reindex ψ.toFun (fun i ↦ (g i).toOrderHom) δ))
        f X β)
      (memberFraming φ (ψ ≫ f) ((transport g δ rfl).obj X) β) := by
  have h := isOpenPullback_member σ (ψ ≫ f) ((transport g δ rfl).obj X) β
  rw [← member_reindex σ ψ g δ f X β] at h
  refine (heq_of_eq (φ.pull_pull _ _ h rfl)).trans ?_
  exact φ.pull_heq h _ (member_reindex σ ψ g δ f X β)

end FamilyBoxes

end Bordism

end Canon

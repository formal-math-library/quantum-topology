/-
Colourings of open-closed surfaces that are constant on connected components.
-/
import Canon.Bordism.OpenClosed.RestrictedTQFT
import Canon.Lemmas.OpenClosedTFT.SumSurface
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Counting colourings of an open-closed surface

For a finite set `X` of colours, a colouring of a surface is a locally constant map to `X`.  The
number of colourings with prescribed values on the enumerated string boundaries is the same for
equivalent surfaces, is the product of matrices under sewing and the product of numbers for a
free union, and is the Kronecker delta for an identity of the sewing category.

## Main statements

* `OpenClosedBorderedSurface.colouringCount`: the number of such colourings.
* `OpenClosedBorderedSurface.colouringCount_of_isEquivalent`,
  `OpenClosedBorderedSurface.colouringCount_of_isSewing`,
  `OpenClosedBorderedSurface.colouringCount_of_isFreeUnion`,
  `OpenClosedBorderedSurface.colouringCount_of_isIdentity`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

universe u w

namespace OpenClosedBorderedSurface

open OpenClosedTopologicalFieldTheory

variable {L : Type w} {S S' S₁ S₂ : OpenClosedBorderedSurface.{u} L}

variable (X : Type*)

/-- A surface has finitely many locally constant maps to a finite set. -/
theorem finite_locallyConstant (S : OpenClosedBorderedSurface.{u} L) [Finite X] :
    Finite (LocallyConstant S.W X) := by
  have : LocallyConnectedSpace S.W :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S.W
  refine Finite.of_injective
    (fun (f : LocallyConstant S.W X) (c : ConnectedComponents S.W) =>
      f (Classical.choose (ConnectedComponents.surjective_coe c))) fun f g h => ?_
  ext x
  have e := ConnectedComponents.coe_eq_coe'.1
    (Classical.choose_spec (ConnectedComponents.surjective_coe (ConnectedComponents.mk x)))
  have key : ∀ k : LocallyConstant S.W X,
      k (Classical.choose (ConnectedComponents.surjective_coe (ConnectedComponents.mk x))) =
        k x := fun k =>
    k.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent e
      mem_connectedComponent
  rw [← key f, ← key g]
  exact congrFun h _

variable {X}

/-- The colouring takes the value `a i` on the `i`-th listed string boundary, for every `i`. -/
def HasBoundaryValues (f : S.W → X) {m : ℕ} (list : Fin m → Fin S.n) (a : Fin m → X) : Prop :=
  ∀ i, ∀ x ∈ (S.piece (list i)).carrier, f x = a i

/-- The values on listed string boundaries are determined by the colouring. -/
theorem HasBoundaryValues.eq {f : S.W → X} {m : ℕ} {list : Fin m → Fin S.n} {a a' : Fin m → X}
    (h : HasBoundaryValues f list a) (h' : HasBoundaryValues f list a') : a = a' := by
  funext i
  obtain ⟨x, hx⟩ := (isConnected_carrier S (list i)).nonempty
  exact (h i x hx).symm.trans (h' i x hx)

/-- A colouring has values on every list of string boundaries. -/
theorem exists_hasBoundaryValues (f : LocallyConstant S.W X) {m : ℕ}
    (list : Fin m → Fin S.n) : ∃ a, HasBoundaryValues f list a := by
  choose x hx using fun i => (isConnected_carrier S (list i)).nonempty
  exact ⟨fun i => f (x i), fun i y hy => f.isLocallyConstant.apply_eq_of_isPreconnected
    (isConnected_carrier S (list i)).isPreconnected hy (hx i)⟩

/-- The number of colourings with the values `a` on the incoming and `b` on the outgoing string
boundaries. -/
def colouringCount (S : OpenClosedBorderedSurface.{u} L) {m n : ℕ} (inc : Fin m → Fin S.n)
    (out : Fin n → Fin S.n) (a : Fin m → X) (b : Fin n → X) : ℕ :=
  Nat.card {f : LocallyConstant S.W X // HasBoundaryValues f inc a ∧ HasBoundaryValues f out b}

/-- Equivalent surfaces have the same numbers of colourings. -/
theorem colouringCount_of_isEquivalent {m n : ℕ} {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}
    {inc' : Fin m → Fin S'.n} {out' : Fin n → Fin S'.n}
    (he : IsEquivalent S S' inc out inc' out') (a : Fin m → X) (b : Fin n → X) :
    colouringCount S inc out a b = colouringCount S' inc' out' a b := by
  obtain ⟨e, -, σ, hσ, hi, ho⟩ := he
  have hc : ∀ k, (S'.piece (σ k)).carrier = e '' (S.piece k).carrier := fun k => by
    rw [← (hσ k).1, carrier_map']
  refine Nat.card_congr
    { toFun := fun f => ⟨f.1.comap ⟨e.symm, e.symm.continuous⟩, ?_, ?_⟩
      invFun := fun g => ⟨g.1.comap ⟨e, e.continuous⟩, ?_, ?_⟩
      left_inv := fun f => Subtype.ext (LocallyConstant.ext fun x => by simp)
      right_inv := fun g => Subtype.ext (LocallyConstant.ext fun x => by simp) }
  · intro i x hx
    rw [← hi i, hc] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using f.2.1 i y hy
  · intro i x hx
    rw [← ho i, hc] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using f.2.2 i y hy
  · intro i x hx
    exact g.2.1 i (e x) (by rw [← hi i, hc]; exact mem_image_of_mem e hx)
  · intro i x hx
    exact g.2.2 i (e x) (by rw [← ho i, hc]; exact mem_image_of_mem e hx)

/-- Two colourings with the same restriction to each of two parts that cover the surface are
equal. -/
theorem locallyConstant_ext_of_union {S₁ S₂ S : OpenClosedBorderedSurface.{u} L}
    {j₁ : S₁.W → S.W} {j₂ : S₂.W → S.W} (hun : range j₁ ∪ range j₂ = univ)
    {f g : LocallyConstant S.W X} (h₁ : ∀ x, f (j₁ x) = g (j₁ x))
    (h₂ : ∀ x, f (j₂ x) = g (j₂ x)) : f = g := by
  ext z
  rcases (hun ▸ mem_univ z : z ∈ range j₁ ∪ range j₂) with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact h₁ x
  · exact h₂ x

/-- Colourings of two parts that agree on the common points paste to a colouring. -/
theorem exists_paste {S₁ S₂ S : OpenClosedBorderedSurface.{u} L} {j₁ : S₁.W → S.W}
    {j₂ : S₂.W → S.W} (hc₁ : Continuous j₁) (hi₁ : Function.Injective j₁)
    (hc₂ : Continuous j₂) (hi₂ : Function.Injective j₂) (hun : range j₁ ∪ range j₂ = univ)
    (f₁ : LocallyConstant S₁.W X) (f₂ : LocallyConstant S₂.W X)
    (hag : ∀ x y, j₁ x = j₂ y → f₁ x = f₂ y) :
    ∃ f : LocallyConstant S.W X, (∀ x, f (j₁ x) = f₁ x) ∧ ∀ y, f (j₂ y) = f₂ y := by
  classical
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have hmem : ∀ z, z ∈ range j₁ ∨ z ∈ range j₂ := fun z => by
    have h := mem_univ z
    rwa [← hun] at h
  let g : S.W → X := fun z =>
    if h : z ∈ range j₁ then f₁ h.choose else f₂ ((hmem z).resolve_left h).choose
  have g₁ : ∀ x, g (j₁ x) = f₁ x := fun x => by
    have h : j₁ x ∈ range j₁ := mem_range_self x
    simp only [g, dif_pos h]
    rw [hi₁ h.choose_spec]
  have g₂ : ∀ y, g (j₂ y) = f₂ y := fun y => by
    by_cases h : j₂ y ∈ range j₁
    · simp only [g, dif_pos h]
      exact hag _ _ h.choose_spec
    · simp only [g, dif_neg h]
      rw [hi₂ ((hmem (j₂ y)).resolve_left h).choose_spec]
  have hc : Continuous g := by
    rw [← continuousOn_univ, ← hun]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isCompact_range hc₁).isClosed
      (isCompact_range hc₂).isClosed
    · rw [← image_univ, (hc₁.isClosedEmbedding hi₁).isInducing.continuousOn_image_iff]
      exact (f₁.continuous.congr fun x => (g₁ x).symm).continuousOn
    · rw [← image_univ, (hc₂.isClosedEmbedding hi₂).isInducing.continuousOn_image_iff]
      exact (f₂.continuous.congr fun x => (g₂ x).symm).continuousOn
  exact ⟨⟨g, (IsLocallyConstant.iff_continuous g).2 hc⟩, g₁, g₂⟩

/-- The colourings of a sewn surface are the pairs of colourings of the two parts with the same
values on the sewn string boundaries. -/
theorem colouringCount_of_isSewing [Fintype X] {m n p : ℕ} {inc₁ : Fin m → Fin S₁.n}
    {out₁ : Fin n → Fin S₁.n} {inc₂ : Fin n → Fin S₂.n} {out₂ : Fin p → Fin S₂.n}
    {inc : Fin m → Fin S.n} {out : Fin p → Fin S.n}
    (hs : IsSewing S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out) (a : Fin m → X) (c : Fin p → X) :
    colouringCount S inc out a c =
      ∑ b : Fin n → X, colouringCount S₁ inc₁ out₁ a b * colouringCount S₂ inc₂ out₂ b c := by
  classical
  have := finite_locallyConstant X S₁
  have := finite_locallyConstant X S₂
  obtain ⟨j₁, j₂, hc₁, hi₁, hc₂, hi₂, -, -, hun, hinter, hsewn, hin, hout, -, -⟩ := hs
  simp only [colouringCount, ← Nat.card_prod]
  rw [← Nat.card_sigma]
  have hag : ∀ (b : Fin n → X) (f₁ : LocallyConstant S₁.W X) (f₂ : LocallyConstant S₂.W X),
      HasBoundaryValues f₁ out₁ b → HasBoundaryValues f₂ inc₂ b →
        ∀ x y, j₁ x = j₂ y → f₁ x = f₂ y := by
    intro b f₁ f₂ h₁ h₂ x y e
    have hz : j₁ x ∈ range j₁ ∩ range j₂ := ⟨mem_range_self x, y, e.symm⟩
    rw [hinter, mem_iUnion] at hz
    obtain ⟨k, hk⟩ := hz
    have hx : x ∈ (S₁.piece (out₁ k)).carrier := hi₁.mem_set_image.1 hk
    rw [(hsewn k).1, e] at hk
    rw [h₁ k x hx, h₂ k y (hi₂.mem_set_image.1 hk)]
  have hp : ∀ q : Σ b : Fin n → X,
      {f : LocallyConstant S₁.W X //
        HasBoundaryValues f inc₁ a ∧ HasBoundaryValues f out₁ b} ×
      {f : LocallyConstant S₂.W X //
        HasBoundaryValues f inc₂ b ∧ HasBoundaryValues f out₂ c},
      ∃ f : LocallyConstant S.W X, (HasBoundaryValues f inc a ∧ HasBoundaryValues f out c) ∧
        (∀ x, f (j₁ x) = q.2.1.1 x) ∧ ∀ y, f (j₂ y) = q.2.2.1 y := by
    rintro ⟨b, ⟨f₁, h₁a, h₁b⟩, f₂, h₂b, h₂c⟩
    obtain ⟨f, hf₁, hf₂⟩ := exists_paste hc₁ hi₁ hc₂ hi₂ hun f₁ f₂ (hag b f₁ f₂ h₁b h₂b)
    refine ⟨f, ⟨fun i z hz => ?_, fun l z hz => ?_⟩, hf₁, hf₂⟩
    · rw [hin i, carrier_map'] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact (hf₁ x).trans (h₁a i x hx)
    · rw [hout l, carrier_map'] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact (hf₂ y).trans (h₂c l y hy)
  choose G hG hG₁ hG₂ using hp
  refine (Nat.card_congr (Equiv.ofBijective (fun q => ⟨G q, hG q⟩) ⟨?_, ?_⟩)).symm
  · rintro ⟨b, f, g⟩ ⟨b', f', g'⟩ h
    have h' := congrArg Subtype.val h
    have hf : f.1 = f'.1 := LocallyConstant.ext fun x =>
      (hG₁ ⟨b, f, g⟩ x).symm.trans ((congrArg (fun F => F (j₁ x)) h').trans (hG₁ ⟨b', f', g'⟩ x))
    have hg : g.1 = g'.1 := LocallyConstant.ext fun y =>
      (hG₂ ⟨b, f, g⟩ y).symm.trans ((congrArg (fun F => F (j₂ y)) h').trans (hG₂ ⟨b', f', g'⟩ y))
    obtain rfl : b = b' := f.2.2.eq (hf ▸ f'.2.2)
    rw [Subtype.ext hf, Subtype.ext hg]
  · rintro ⟨f, hfa, hfc⟩
    obtain ⟨b, hb⟩ := exists_hasBoundaryValues (f.comap ⟨j₁, hc₁⟩) out₁
    let q : Σ b : Fin n → X,
        {f : LocallyConstant S₁.W X //
          HasBoundaryValues f inc₁ a ∧ HasBoundaryValues f out₁ b} ×
        {f : LocallyConstant S₂.W X //
          HasBoundaryValues f inc₂ b ∧ HasBoundaryValues f out₂ c} :=
      ⟨b, ⟨f.comap ⟨j₁, hc₁⟩, fun i x hx => hfa i _ (by
          rw [hin i, carrier_map']; exact mem_image_of_mem j₁ hx), hb⟩,
        ⟨f.comap ⟨j₂, hc₂⟩, fun k y hy => by
          have hy' : j₂ y ∈ j₁ '' (S₁.piece (out₁ k)).carrier := by
            rw [(hsewn k).1]; exact mem_image_of_mem j₂ hy
          obtain ⟨x, hx, e⟩ := hy'
          rw [← hb k x hx]
          change f (j₂ y) = f (j₁ x)
          rw [e],
          fun l y hy => hfc l _ (by
            rw [hout l, carrier_map']; exact mem_image_of_mem j₂ hy)⟩⟩
    exact ⟨q, Subtype.ext (locallyConstant_ext_of_union hun (hG₁ q) (hG₂ q))⟩

/-- The colourings of a free union are the pairs of colourings of the two parts. -/
theorem colouringCount_of_isFreeUnion {m₁ n₁ m₂ n₂ : ℕ}
    {inc₁ : Fin m₁ → Fin S₁.n} {out₁ : Fin n₁ → Fin S₁.n} {inc₂ : Fin m₂ → Fin S₂.n}
    {out₂ : Fin n₂ → Fin S₂.n} {inc : Fin (m₁ + m₂) → Fin S.n} {out : Fin (n₁ + n₂) → Fin S.n}
    (hu : IsFreeUnion S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out) (a₁ : Fin m₁ → X) (a₂ : Fin m₂ → X)
    (b₁ : Fin n₁ → X) (b₂ : Fin n₂ → X) :
    colouringCount S inc out (Fin.append a₁ a₂) (Fin.append b₁ b₂) =
      colouringCount S₁ inc₁ out₁ a₁ b₁ * colouringCount S₂ inc₂ out₂ a₂ b₂ := by
  obtain ⟨j₁, j₂, hc₁, hi₁, hc₂, hi₂, -, -, hcompl, hin, hout, -, -⟩ := hu
  have hun : range j₁ ∪ range j₂ = univ := hcompl.sup_eq_top
  simp only [colouringCount, ← Nat.card_prod]
  have himg : ∀ {k : Fin S.n} {W' : Type u} (j : W' → S.W) (p : Piece W'),
      S.piece k = p.map j → (S.piece k).carrier = j '' p.carrier :=
    fun j p h => by rw [h, carrier_map']
  have hiff : ∀ {m m' : ℕ} (l₁ : Fin m → Fin S₁.n) (l₂ : Fin m' → Fin S₂.n)
      (l : Fin (m + m') → Fin S.n), (∀ i, S.piece (l i) =
        Fin.append (fun k => (S₁.piece (l₁ k)).map j₁) (fun k => (S₂.piece (l₂ k)).map j₂) i) →
      ∀ (f : S.W → X) (c₁ : Fin m → X) (c₂ : Fin m' → X),
        HasBoundaryValues f l (Fin.append c₁ c₂) ↔
          HasBoundaryValues (f ∘ j₁) l₁ c₁ ∧ HasBoundaryValues (f ∘ j₂) l₂ c₂ := by
    intro m m' l₁ l₂ l hl f c₁ c₂
    refine ⟨fun h => ⟨fun i x hx => ?_, fun i x hx => ?_⟩, fun ⟨h₁, h₂⟩ i z hz => ?_⟩
    · have e := himg j₁ _ ((hl (Fin.castAdd m' i)).trans (Fin.append_left _ _ i))
      simpa using h (Fin.castAdd m' i) (j₁ x) (e ▸ mem_image_of_mem j₁ hx)
    · have e := himg j₂ _ ((hl (Fin.natAdd m i)).trans (Fin.append_right _ _ i))
      simpa using h (Fin.natAdd m i) (j₂ x) (e ▸ mem_image_of_mem j₂ hx)
    · induction i using Fin.addCases with
      | left i =>
        rw [himg j₁ _ ((hl (Fin.castAdd m' i)).trans (Fin.append_left _ _ i))] at hz
        obtain ⟨x, hx, rfl⟩ := hz
        rw [Fin.append_left]
        exact h₁ i x hx
      | right i =>
        rw [himg j₂ _ ((hl (Fin.natAdd m i)).trans (Fin.append_right _ _ i))] at hz
        obtain ⟨x, hx, rfl⟩ := hz
        rw [Fin.append_right]
        exact h₂ i x hx
  have hdis : ∀ x y, j₁ x ≠ j₂ y := fun x y e =>
    Set.disjoint_left.1 hcompl.disjoint (mem_range_self x) ⟨y, e.symm⟩
  refine Nat.card_congr (Equiv.ofBijective (fun f =>
    (⟨f.1.comap ⟨j₁, hc₁⟩, ((hiff _ _ _ hin _ _ _).1 f.2.1).1, ((hiff _ _ _ hout _ _ _).1 f.2.2).1⟩,
     ⟨f.1.comap ⟨j₂, hc₂⟩, ((hiff _ _ _ hin _ _ _).1 f.2.1).2,
       ((hiff _ _ _ hout _ _ _).1 f.2.2).2⟩)) ⟨?_, ?_⟩)
  · intro f g h
    refine Subtype.ext (locallyConstant_ext_of_union hun ?_ ?_)
    · exact fun x => congrArg (fun F => F.1.1 x) h
    · exact fun x => congrArg (fun F => F.2.1 x) h
  · rintro ⟨⟨f₁, h₁a, h₁b⟩, f₂, h₂a, h₂b⟩
    obtain ⟨f, hf₁, hf₂⟩ :=
      exists_paste hc₁ hi₁ hc₂ hi₂ hun f₁ f₂ fun x y e => absurd e (hdis x y)
    have e₁ : f ∘ j₁ = f₁ := funext hf₁
    have e₂ : f ∘ j₂ = f₂ := funext hf₂
    exact ⟨⟨f, (hiff _ _ _ hin f a₁ a₂).2 ⟨e₁ ▸ h₁a, e₂ ▸ h₂a⟩,
        (hiff _ _ _ hout f b₁ b₂).2 ⟨e₁ ▸ h₁b, e₂ ▸ h₂b⟩⟩,
      Prod.ext (Subtype.ext (LocallyConstant.ext hf₁)) (Subtype.ext (LocallyConstant.ext hf₂))⟩

/-- On an identity of the sewing category a colouring has the same value at the two ends of each
part and is determined by these values. -/
theorem colouringCount_of_isIdentity [DecidableEq X] {m : ℕ} {s : Fin m → Option (L × L)}
    {inc out : Fin m → Fin S.n} (hS : IsIdentity S s inc out) (a b : Fin m → X) :
    colouringCount S inc out a b = if a = b then 1 else 0 := by
  obtain ⟨U, hU, hdisj, hcov, hpart⟩ := hS
  have hconn : ∀ i, IsPreconnected (U i) := by
    intro i
    have h := (hpart i).2.2
    have key : ConnectedSpace (U i) := by
      revert h
      cases s i with
      | none =>
        intro h
        obtain ⟨e⟩ := h
        exact e.symm.surjective.connectedSpace e.symm.continuous
      | some ab =>
        intro h
        obtain ⟨e⟩ := h
        exact e.symm.surjective.connectedSpace e.symm.continuous
    exact (isConnected_iff_connectedSpace.2 key).isPreconnected
  have hmem : ∀ z, ∃ i, z ∈ U i := fun z => mem_iUnion.1 (hcov ▸ mem_univ z)
  by_cases h : a = b
  · subst h
    rw [if_pos rfl]
    have huniq : ∀ {z i j}, z ∈ U i → z ∈ U j → i = j := fun {z i j} hi hj => by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj i j hne) hi hj
    let idx : S.W → Fin m := fun z => (hmem z).choose
    have hidx : ∀ {z i}, z ∈ U i → idx z = i := fun {z i} hz =>
      huniq (hmem z).choose_spec hz
    have hlc : IsLocallyConstant fun z => a (idx z) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
        filter_upwards [(hU _).2.mem_nhds (hmem z).choose_spec] with w hw
        rw [hidx hw]
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => ?_⟩, ⟨⟨⟨_, hlc⟩, ?_, ?_⟩⟩⟩
    · refine Subtype.ext (LocallyConstant.ext fun z => ?_)
      obtain ⟨i, hi⟩ := hmem z
      obtain ⟨x, hx⟩ := (isConnected_carrier S (inc i)).nonempty
      have k : ∀ F : {f : LocallyConstant S.W X //
          HasBoundaryValues f inc a ∧ HasBoundaryValues f out a}, F.1 z = a i := fun F =>
        (F.1.isLocallyConstant.apply_eq_of_isPreconnected (hconn i) hi ((hpart i).1 hx)).trans
          (F.2.1 i x hx)
      rw [k f, k g]
    · intro i x hx
      exact congrArg a (hidx ((hpart i).1 hx))
    · intro i x hx
      exact congrArg a (hidx ((hpart i).2.1 hx))
  · rw [if_neg h]
    have : IsEmpty {f : LocallyConstant S.W X //
        HasBoundaryValues f inc a ∧ HasBoundaryValues f out b} := ⟨fun f => h (funext fun i => by
      obtain ⟨x, hx⟩ := (isConnected_carrier S (inc i)).nonempty
      obtain ⟨y, hy⟩ := (isConnected_carrier S (out i)).nonempty
      exact (f.2.1 i x hx).symm.trans ((f.1.isLocallyConstant.apply_eq_of_isPreconnected
        (hconn i) ((hpart i).1 hx) ((hpart i).2.1 hy)).trans (f.2.2 i y hy)))⟩
    exact Nat.card_of_isEmpty

/-- Listing the outgoing string boundaries in another order permutes their values. -/
theorem colouringCount_comp_out {m n n' : ℕ} (inc : Fin m → Fin S.n) (out : Fin n → Fin S.n)
    (σ : Fin n' ≃ Fin n) (a : Fin m → X) (b : Fin n → X) :
    colouringCount S inc (fun j => out (σ j)) a (b ∘ σ) = colouringCount S inc out a b := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun f => and_congr_right fun _ => ?_)
  refine ⟨fun h j x hx => ?_, fun h j => h (σ j)⟩
  have := h (σ.symm j) x (by simpa using hx)
  simpa using this

end OpenClosedBorderedSurface

end

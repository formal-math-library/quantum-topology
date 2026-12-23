/-
The lifts of a web to the pieces of a surface, in two steps.
-/
import Canon.Lemmas.Skein.SLnCut.Lifts

/-!
# Lifting to the pieces through an intermediate surface

A family of maps `χ f : D → S` cuts a web of `S` into a family of webs of `D`, one for each
index: its lifts are the families with the preimages of the oriented framed points and vertices
and with matching states at identified points (`Skein.FramedWeb.faceLifts`).  If the maps factor
through `pr : S₁ → S`, the lifts to the pieces are those of the lifts along `pr`, each family
occurring once, so the sums over them agree (`Skein.FramedWeb.finsum_faceLifts`).  This is what
makes cutting along several arcs independent of the order.
-/

open scoped Manifold ContDiff
open Set

universe u

noncomputable section

namespace Skein.FramedWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ : Type u}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D] {F : Type*} {n : ℕ}

/-- The lifts of a web `W` to the pieces `χ f : D → S`: families of webs of `D` with the
preimages of the oriented framed points and vertices of `W`, the states of `W` over the boundary
of `S`, and the same state at two points that the maps identify. -/
def faceLifts (χ : F → D → S) (W : FramedWeb I S n) : Set (F → FramedWeb I D n) :=
  {L | (∀ f, (L f).frames = tangentPairMap (Prod.map (χ f) (id : ℝ → ℝ)) ⁻¹' W.frames ∧
      (L f).vertices = Prod.map (χ f) id ⁻¹' W.vertices ∧
      ∀ k p, χ f p.1 ∈ I.boundary S →
        (p ∈ (L f).states k ↔ Prod.map (χ f) id p ∈ W.states k)) ∧
    ∀ k f g x y h, χ f x = χ g y → ((x, h) ∈ (L f).states k ↔ (y, h) ∈ (L g).states k)}

/-- Finitely many webs have given oriented framed points and vertices. -/
theorem finite_setOf_frames_eq (A : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)))
    (V : Set (S × ℝ)) : {W : FramedWeb I S n | W.frames = A ∧ W.vertices = V}.Finite := by
  rcases Set.eq_empty_or_nonempty {W : FramedWeb I S n | W.frames = A ∧ W.vertices = V} with
    h | ⟨W₀, hW₀⟩
  · rw [h]
    exact finite_empty
  · refine Set.Finite.of_finite_image (f := FramedWeb.states) ?_ ?_
    · refine (Set.Finite.pi' fun _ : Fin n => W₀.finite_carrier_boundary.finite_subsets).subset ?_
      rintro _ ⟨W, hW, rfl⟩ k p hp
      obtain ⟨hc, hb⟩ := W.states_subset hp
      refine ⟨?_, hb⟩
      rwa [carrier, hW₀.1, ← hW.1]
    · intro W hW W' hW' h
      exact FramedWeb.ext (hW.1.trans hW'.1.symm) (hW.2.trans hW'.2.symm) h

/-- A web has finitely many lifts to finitely many pieces. -/
theorem finite_faceLifts [Finite F] (χ : F → D → S) (W : FramedWeb I S n) :
    (W.faceLifts χ).Finite :=
  (Set.Finite.pi' fun f => finite_setOf_frames_eq (I := I) (n := n)
    (tangentPairMap (Prod.map (χ f) (id : ℝ → ℝ)) ⁻¹' W.frames)
    (Prod.map (χ f) id ⁻¹' W.vertices)).subset fun _ hL f => ⟨(hL.1 f).1, (hL.1 f).2.1⟩

variable {pr : S₁ → S} {χ : F → D → S} {χ₁ : F → D → S₁} {W : FramedWeb I S n}

omit [IsManifold I ∞ S] [IsManifold I ∞ S₁] [IsManifold I ∞ D] in
/-- Maps that factor compose on pairs of tangent vectors. -/
theorem tangentPairMap_prodMap_comp (hcomp : ∀ f x, pr (χ₁ f x) = χ f x)
    (hpr : ∀ y, MDifferentiableAt I I pr y) (hχ₁ : ∀ f x, MDifferentiableAt I I (χ₁ f) x) (f : F)
    (v : TangentPair (I.prod 𝓘(ℝ, ℝ)) (D × ℝ)) :
    tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
        (tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (Prod.map (χ₁ f) (id : ℝ → ℝ)) v) =
      tangentPairMap (Prod.map (χ f) (id : ℝ → ℝ)) v := by
  obtain ⟨p, a, b⟩ := v
  have hfun : Prod.map (χ f) (id : ℝ → ℝ) = Prod.map pr id ∘ Prod.map (χ₁ f) id := by
    funext ⟨x, y⟩
    simp [hcomp]
  have hd := mfderiv_comp p (MDifferentiableAt.prodMap' (hpr _) mdifferentiableAt_id)
    (MDifferentiableAt.prodMap' (hχ₁ f p.1) (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := p.2)))
  rw [hfun]
  unfold tangentPairMap
  refine tangentPair_ext rfl ?_ ?_ <;>
  · rw [hd]
    rfl

/-- The lifts to the pieces of a lift are lifts to the pieces. -/
theorem mem_faceLifts_of_mem (hcomp : ∀ f x, pr (χ₁ f x) = χ f x)
    (hpr : ∀ y, MDifferentiableAt I I pr y) (hχ₁ : ∀ f x, MDifferentiableAt I I (χ₁ f) x)
    (hbd : ∀ y, pr y ∈ I.boundary S → y ∈ I.boundary S₁)
    (hpair : ∀ a b, pr a = pr b → a = b ∨ (a ∈ I.boundary S₁ ∧ b ∈ I.boundary S₁))
    {U : FramedWeb I S₁ n} (hU : U ∈ W.lifts pr) {L : F → FramedWeb I D n}
    (hL : L ∈ U.faceLifts χ₁) : L ∈ W.faceLifts χ := by
  refine ⟨fun f => ⟨?_, ?_, fun k p hp => ?_⟩, fun k f g x y h he => ?_⟩
  · rw [(hL.1 f).1, hU.1]
    ext v
    simp only [mem_preimage, tangentPairMap_prodMap_comp hcomp hpr hχ₁ f v]
  · rw [(hL.1 f).2.1, hU.2.1]
    ext ⟨x, y⟩
    simp [hcomp]
  · have hp' : pr (χ₁ f p.1) ∈ I.boundary S := by rwa [hcomp]
    obtain ⟨x, y⟩ := p
    rw [(hL.1 f).2.2 k (x, y) (hbd _ hp'), hU.2.2.1 k (Prod.map (χ₁ f) id (x, y)) hp']
    simp [hcomp]
  · rw [← hcomp, ← hcomp] at he
    rcases hpair _ _ he with e | ⟨hx, hy⟩
    · exact hL.2 k f g x y h e
    · rw [(hL.1 f).2.2 k (x, h) hx, (hL.1 g).2.2 k (y, h) hy]
      exact hU.2.2.2 k _ _ h he

/-- Lifts with a common lift to the pieces coincide. -/
theorem pairwiseDisjoint_faceLifts
    (hcov : ∀ y ∈ I.boundary S₁, ∃ f x, χ₁ f x = y) :
    (W.lifts pr).PairwiseDisjoint fun U => U.faceLifts χ₁ := by
  intro U hU U' hU' hne
  refine Set.disjoint_left.2 fun L hL hL' => hne ?_
  refine FramedWeb.ext (hU.1.trans hU'.1.symm) (hU.2.1.trans hU'.2.1.symm) (funext fun k => ?_)
  ext ⟨y, h⟩
  constructor <;> intro hy
  · obtain ⟨f, x, rfl⟩ := hcov y (U.states_subset hy).2
    exact ((hL'.1 f).2.2 k (x, h) (U.states_subset hy).2).1
      (((hL.1 f).2.2 k (x, h) (U.states_subset hy).2).2 hy)
  · obtain ⟨f, x, rfl⟩ := hcov y (U'.states_subset hy).2
    exact ((hL.1 f).2.2 k (x, h) (U'.states_subset hy).2).1
      (((hL'.1 f).2.2 k (x, h) (U'.states_subset hy).2).2 hy)

/-- Every lift to the pieces comes from a lift. -/
theorem exists_lift_of_mem_faceLifts (hcomp : ∀ f x, pr (χ₁ f x) = χ f x)
    (hpr : ∀ y, MDifferentiableAt I I pr y) (hχ₁ : ∀ f x, MDifferentiableAt I I (χ₁ f) x)
    (hsurj : ∀ f p, Function.Surjective
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map (χ₁ f) (id : ℝ → ℝ)) p))
    (hbd : ∀ y, pr y ∈ I.boundary S → y ∈ I.boundary S₁)
    (hbd₁ : ∀ f x, χ₁ f x ∈ I.boundary S₁ → x ∈ I.boundary D)
    (hpair : ∀ a b, pr a = pr b → a = b ∨ (a ∈ I.boundary S₁ ∧ b ∈ I.boundary S₁))
    (hcov : ∀ y ∈ I.boundary S₁, ∃ f x, χ₁ f x = y) (hW : (W.lifts pr).Nonempty)
    {L : F → FramedWeb I D n} (hL : L ∈ W.faceLifts χ) :
    ∃ U ∈ W.lifts pr, L ∈ U.faceLifts χ₁ := by
  obtain ⟨U₀, hU₀⟩ := hW
  have hframes : ∀ f, (L f).frames =
      tangentPairMap (Prod.map (χ₁ f) (id : ℝ → ℝ)) ⁻¹' U₀.frames := fun f => by
    rw [(hL.1 f).1, hU₀.1]
    ext v
    simp only [mem_preimage, tangentPairMap_prodMap_comp hcomp hpr hχ₁ f v]
  let T : Fin n → Set (S₁ × ℝ) := fun k =>
    {p | p.1 ∈ I.boundary S₁ ∧ ∃ f x, χ₁ f x = p.1 ∧ (x, p.2) ∈ (L f).states k}
  have hcar : ∀ f x h, (x, h) ∈ (L f).carrier ↔ (χ₁ f x, h) ∈ U₀.carrier := by
    intro f x h
    constructor
    · rintro ⟨v, hv, hvp⟩
      rw [hframes f] at hv
      exact ⟨_, hv, by simp [tangentPairMap, hvp]⟩
    · rintro ⟨⟨q, a, b⟩, hv, hq⟩
      obtain rfl : q = Prod.map (χ₁ f) id (x, h) := hq
      obtain ⟨a', rfl⟩ := hsurj f (x, h) a
      obtain ⟨b', rfl⟩ := hsurj f (x, h) b
      exact ⟨⟨(x, h), a', b'⟩, by rw [hframes f]; exact hv, rfl⟩
  have hTsub : ∀ k, ∀ p ∈ T k, p ∈ U₀.carrier ∧ p.1 ∈ I.boundary S₁ := by
    rintro k ⟨y, h⟩ ⟨hy, f, x, rfl, hx⟩
    exact ⟨(hcar f x h).1 ((L f).states_subset hx).1, hy⟩
  have hT : ∀ k f x h, χ₁ f x ∈ I.boundary S₁ →
      ((χ₁ f x, h) ∈ T k ↔ (x, h) ∈ (L f).states k) := by
    intro k f x h hb
    constructor
    · rintro ⟨-, g, y, hy, hyk⟩
      have hy' : χ₁ g y = χ₁ f x := hy
      refine (hL.2 k g f y x h ?_).1 hyk
      rw [← hcomp, ← hcomp, hy']
    · exact fun hx => ⟨hb, f, x, rfl, hx⟩
  have hTu : ∀ p ∈ U₀.carrier, p.1 ∈ I.boundary S₁ → ∃! k, p ∈ T k := by
    rintro ⟨y, h⟩ hp hb
    obtain ⟨f, x, rfl⟩ := hcov y hb
    obtain ⟨k, hk, hku⟩ := (L f).existsUnique_states ((hcar f x h).2 hp) (hbd₁ f x hb)
    exact ⟨k, (hT k f x h hb).2 hk, fun k' hk' => hku k' ((hT k' f x h hb).1 hk')⟩
  obtain ⟨U, hUf, hUv, hUs⟩ := U₀.exists_withStates hTsub hTu
  refine ⟨U, ⟨hUf.trans hU₀.1, hUv.trans hU₀.2.1, fun k p hp => ?_, fun k a b h hab => ?_⟩,
    fun f => ⟨by rw [hUf]; exact hframes f, ?_, fun k p hp => ?_⟩, fun k f g x y h he => ?_⟩
  · obtain ⟨y, h⟩ := p
    obtain ⟨f, x, rfl⟩ := hcov y (hbd y hp)
    rw [hUs, hT k f x h (hbd _ hp), (hL.1 f).2.2 k (x, h) (by rwa [← hcomp])]
    simp [hcomp]
  · rcases hpair a b hab with e | ⟨ha, hb⟩
    · rw [e]
    · obtain ⟨f, x, rfl⟩ := hcov a ha
      obtain ⟨g, y, rfl⟩ := hcov b hb
      rw [hUs, hT k f x h ha, hT k g y h hb]
      exact hL.2 k f g x y h (by rw [← hcomp, ← hcomp, hab])
  · rw [(hL.1 f).2.1, hUv, hU₀.2.1]
    ext ⟨x, y⟩
    simp [hcomp]
  · rw [hUs]
    exact (hT k f p.1 p.2 hp).symm
  · exact hL.2 k f g x y h (by rw [← hcomp, ← hcomp, he])

/-- **The sum over the lifts to the pieces, in two steps.** -/
theorem finsum_faceLifts [Finite F] (hcomp : ∀ f x, pr (χ₁ f x) = χ f x)
    (hpr : ∀ y, MDifferentiableAt I I pr y) (hχ₁ : ∀ f x, MDifferentiableAt I I (χ₁ f) x)
    (hsurj : ∀ f p, Function.Surjective
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map (χ₁ f) (id : ℝ → ℝ)) p))
    (hbd : ∀ y, pr y ∈ I.boundary S → y ∈ I.boundary S₁)
    (hbd₁ : ∀ f x, χ₁ f x ∈ I.boundary S₁ → x ∈ I.boundary D)
    (hpair : ∀ a b, pr a = pr b → a = b ∨ (a ∈ I.boundary S₁ ∧ b ∈ I.boundary S₁))
    (hcov : ∀ y ∈ I.boundary S₁, ∃ f x, χ₁ f x = y) (hW : (W.lifts pr).Nonempty)
    (hfin : (W.lifts pr).Finite) {M : Type*} [AddCommMonoid M]
    (g : (F → FramedWeb I D n) → M) :
    ∑ᶠ L ∈ W.faceLifts χ, g L = ∑ᶠ U ∈ W.lifts pr, ∑ᶠ L ∈ U.faceLifts χ₁, g L := by
  have heq : W.faceLifts χ = ⋃ U ∈ W.lifts pr, U.faceLifts χ₁ := by
    ext L
    simp only [mem_iUnion, exists_prop]
    exact ⟨exists_lift_of_mem_faceLifts hcomp hpr hχ₁ hsurj hbd hbd₁ hpair hcov hW,
      fun ⟨U, hU, hL⟩ => mem_faceLifts_of_mem hcomp hpr hχ₁ hbd hpair hU hL⟩
  rw [heq, finsum_mem_biUnion (pairwiseDisjoint_faceLifts hcov) hfin
    fun U _ => finite_faceLifts χ₁ U]

end Skein.FramedWeb

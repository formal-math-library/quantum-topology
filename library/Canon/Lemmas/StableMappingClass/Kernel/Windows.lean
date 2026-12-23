/-
Three-handle windows modulo the separating twists.
-/
import Canon.Lemmas.StableMappingClass.Kernel.WindowTau

/-!
# Windows of three handles

Let `K` be a normal subgroup of the stabiliser of the surface word that holds the separating
twists, and suppose that in genus three such a subgroup holds the kernel of `tau`.  Then modulo
`K` an element of the Torelli group of three of the handles is determined by its value, so it is a
product of those with decomposable values, and those supported on two handles do not depend on
the window.

## Main definitions

* `StableMappingClass.Kernel.windowHom`
* `StableMappingClass.Kernel.WindowData`

## Main results

* `StableMappingClass.Kernel.WindowData.windowHom_congr`, `mem_closure_of_tau_mem_span`
-/

open Surface Surface.Johnson
open StableMappingClass.Johnson (wordTorelli tau wordTorelli_le_wordStabilizer)
open StableMappingClass.Handles (stabExt)

noncomputable section

namespace StableMappingClass.Kernel

variable {g k l : ℕ}

/-- An element of the Torelli group in the stabiliser of the word. -/
abbrev torelliIncl (g : ℕ) : wordTorelli g →* wordStabilizer g :=
  Subgroup.inclusion wordTorelli_le_wordStabilizer

/-- Extensions compose. -/
theorem stabExt_stabExt (T : Fin k ↪o Fin g) (W : Fin l ↪o Fin k) (α : wordStabilizer l) :
    stabExt T (stabExt W α) = stabExt (W.trans T) α :=
  Subtype.ext (Handles.ext_ext T W α)

/-- The wedge of three basis classes. -/
def wedgeBasis (p : Fin 3 → Fin g ⊕ Fin g) : ⋀[ℤ]^3 (Homology g) :=
  exteriorPower.ιMulti ℤ 3 fun j => Finsupp.single (p j) 1

/-- The wedges of basis classes span. -/
theorem span_wedgeBasis (g : ℕ) :
    Submodule.span ℤ (Set.range (wedgeBasis (g := g))) = ⊤ := by
  classical
  let : LinearOrder (Fin g ⊕ Fin g) := linearOrderOfSTO WellOrderingRel
  rw [eq_top_iff, ← exteriorPower.ιMulti_family_span_of_span ℤ
    (Module.Basis.span_eq (Finsupp.basisSingleOne : Module.Basis (Fin g ⊕ Fin g) ℤ (Homology g)))]
  refine Submodule.span_mono ?_
  rintro _ ⟨s, rfl⟩
  simp only [exteriorPower.ιMulti_family, Finsupp.coe_basisSingleOne, Set.mem_range, wedgeBasis]
  exact ⟨_, rfl⟩

/-- The extension carries a wedge of basis classes to that of their images. -/
theorem map_wedgeBasis (T : Fin k ↪o Fin g) (p : Fin 3 → Fin k ⊕ Fin k) :
    exteriorPower.map 3 (Unimodular.inclVec T) (wedgeBasis p) =
      wedgeBasis (Sum.map T T ∘ p) := by
  rw [wedgeBasis, exteriorPower.map_apply_ιMulti, wedgeBasis]
  congr 1
  funext j
  exact Unimodular.inclVec_single T (p j) 1

/-- A wedge with a repeated class vanishes. -/
theorem wedgeBasis_eq_zero {p : Fin 3 → Fin g ⊕ Fin g} (hp : ¬Function.Injective p) :
    wedgeBasis p = 0 := by
  obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.1 hp
  exact AlternatingMap.map_eq_zero_of_eq _ _ (by rw [he]) hne

/-- Classes of chosen handles come from them. -/
theorem exists_sumMap_eq {α : Type*} (T : Fin k ↪o Fin g) (q : α → Fin g ⊕ Fin g)
    (h : ∀ a, Sum.elim id id (q a) ∈ Set.range T) :
    ∃ r : α → Fin k ⊕ Fin k, Sum.map T T ∘ r = q := by
  choose f hf using h
  refine ⟨fun a => Sum.map (fun _ => f a) (fun _ => f a) (q a), funext fun a => ?_⟩
  have ha := hf a
  rcases hq : q a with i | i <;> rw [hq] at ha <;>
    simp_all [Sum.map]

/-- A window inside a larger one. -/
theorem exists_trans_eq (T : Fin k ↪o Fin g) (W : Fin l ↪o Fin g)
    (h : ∀ i, W i ∈ Set.range T) : ∃ W' : Fin l ↪o Fin k, W'.trans T = W := by
  choose f hf using h
  exact ⟨OrderEmbedding.ofMapLEIff f fun i j => by rw [← T.le_iff_le, hf, hf, W.le_iff_le],
    RelEmbedding.ext hf⟩

/-- At most three handles lie in one window. -/
theorem exists_window (hg : 3 ≤ g) (c : Finset (Fin g)) (hc : c.card ≤ 3) :
    ∃ T : Fin 3 ↪o Fin g, ∀ x ∈ c, x ∈ Set.range T := by
  obtain ⟨d, hcd, hd⟩ := Finset.exists_superset_card_eq hc (by simpa using hg)
  exact ⟨d.orderEmbOfFin hd, fun x hx => by
    rw [Finset.range_orderEmbOfFin]
    exact hcd hx⟩

variable (K : Subgroup (wordStabilizer g)) [K.Normal]

/-- The Torelli group of the chosen handles modulo `K`. -/
def windowHom (T : Fin k ↪o Fin g) : wordTorelli k →* wordStabilizer g ⧸ K :=
  (QuotientGroup.mk' K).comp ((stabExt T).comp (torelliIncl k))

/-- The classes of the elements of three handles. -/
def windowSpan : Subgroup (wordStabilizer g ⧸ K) :=
  Subgroup.closure {q | ∃ (T : Fin 3 ↪o Fin g) (z : wordTorelli 3), windowHom K T z = q}

/-- What the reduction knows: `K` holds the separating twists, and in genus three such normal
subgroups hold the kernel of `tau`. -/
structure WindowData : Prop where
  three_le : 3 ≤ g
  seps : ∀ p q (hq : q ≤ g), Torelli.sepTwist p q hq ∈ K
  three : ∀ L : Subgroup (wordStabilizer 3), L.Normal →
    (∀ p q (hq : q ≤ 3), Torelli.sepTwist p q hq ∈ L) →
    ∀ α : wordTorelli 3, tau 3 α = 1 → (⟨α, α.2.1⟩ : wordStabilizer 3) ∈ L

variable {K}

/-- A window inside a larger one gives the same class. -/
theorem windowHom_trans (T : Fin k ↪o Fin g) (W : Fin l ↪o Fin k) (z : wordTorelli l) :
    windowHom K (W.trans T) z = windowHom K T (torelliExt W z) :=
  congrArg (QuotientGroup.mk' K) (stabExt_stabExt T W (torelliIncl l z)).symm

/-- The classes of three handles lie in the span. -/
theorem windowHom_mem_windowSpan (T : Fin 3 ↪o Fin g) (z : wordTorelli 3) :
    windowHom K T z ∈ windowSpan K :=
  Subgroup.subset_closure ⟨T, z, rfl⟩

/-- Conjugation inside a window. -/
theorem conj_windowHom (T : Fin k ↪o Fin g) (W : Fin l ↪o Fin k) (γ : wordStabilizer l)
    (z : wordTorelli k) :
    (stabExt (W.trans T) γ : wordStabilizer g ⧸ K) * windowHom K T z *
        (stabExt (W.trans T) γ : wordStabilizer g ⧸ K)⁻¹ =
      windowHom K T (Johnson.conjTorelli (stabExt W γ) z) := by
  rw [← stabExt_stabExt]
  have e : torelliIncl k (Johnson.conjTorelli (stabExt W γ) z) =
      stabExt W γ * torelliIncl k z * (stabExt W γ)⁻¹ := rfl
  simp [windowHom, e]

namespace WindowData

variable (D : WindowData K)
include D

/-- In a window an element is determined by its value. -/
theorem windowHom_congr (T : Fin 3 ↪o Fin g) {y y' : wordTorelli 3}
    (h : tau 3 y = tau 3 y') : windowHom K T y = windowHom K T y' := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  refine (QuotientGroup.eq_one_iff _).2 (D.three (K.comap (stabExt T)) inferInstance
    (fun p q hq => mk_ext_sepTwist ‹_› D.seps T hq) (y * y'⁻¹) ?_)
  rw [map_mul, map_inv, h, mul_inv_cancel]

/-- An element with value in a span is a product of elements with the spanning values. -/
theorem mem_closure_of_tau_mem_span (T : Fin 3 ↪o Fin g)
    {P : Set (Fin 3 → Fin 3 ⊕ Fin 3)} {y : wordTorelli 3}
    (hy : (tau 3 y).toAdd ∈ Submodule.span ℤ (wedgeBasis '' P)) :
    windowHom K T y ∈ Subgroup.closure
      {q | ∃ p ∈ P, ∃ z, (tau 3 z).toAdd = wedgeBasis p ∧ windowHom K T z = q} := by
  suffices h : ∀ t ∈ Submodule.span ℤ (wedgeBasis '' P), ∀ y : wordTorelli 3,
      (tau 3 y).toAdd = t → windowHom K T y ∈ Subgroup.closure
        {q | ∃ p ∈ P, ∃ z, (tau 3 z).toAdd = wedgeBasis p ∧ windowHom K T z = q} from
    h _ hy y rfl
  intro t ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, hp, rfl⟩ := ht
    exact fun y hy => Subgroup.subset_closure ⟨p, hp, y, hy, rfl⟩
  | zero =>
    intro y hy
    rw [D.windowHom_congr T (y' := 1) (Multiplicative.toAdd.injective (by simpa using hy)),
      map_one]
    exact one_mem _
  | add a b _ _ ha hb =>
    intro y hy
    obtain ⟨ya, hya⟩ := Johnson.tau_surjective (g := 3) (Multiplicative.ofAdd a)
    obtain ⟨yb, hyb⟩ := Johnson.tau_surjective (g := 3) (Multiplicative.ofAdd b)
    rw [D.windowHom_congr T (y' := ya * yb) (Multiplicative.toAdd.injective
      (by simpa [hya, hyb] using hy)), map_mul]
    exact mul_mem (ha ya (by rw [hya]; rfl)) (hb yb (by rw [hyb]; rfl))
  | smul c a _ ha =>
    intro y hy
    obtain ⟨ya, hya⟩ := Johnson.tau_surjective (g := 3) (Multiplicative.ofAdd a)
    rw [D.windowHom_congr T (y' := ya ^ c) (Multiplicative.toAdd.injective
      (by simpa [hya] using hy)), map_zpow]
    exact Subgroup.zpow_mem _ (ha ya (by rw [hya]; rfl)) c

/-- An element whose value is a wedge of classes of the handles of a smaller window comes from
that window. -/
theorem windowHom_eq_of_subwindow (T : Fin 3 ↪o Fin g) (W : Fin l ↪o Fin 3)
    {p : Fin 3 → Fin l ⊕ Fin l} {y : wordTorelli 3}
    (hy : (tau 3 y).toAdd = wedgeBasis (Sum.map W W ∘ p)) {z : wordTorelli l}
    (hz : (tau l z).toAdd = wedgeBasis p) : windowHom K T y = windowHom K (W.trans T) z := by
  rw [windowHom_trans]
  refine D.windowHom_congr T (Multiplicative.toAdd.injective ?_)
  rw [tau_torelliExt, hy, hz, map_wedgeBasis]

/-- **Relocation.** Elements of two windows with the same wedge of basis classes for their values
have the same class. -/
theorem windowHom_eq_of_wedge {T T' : Fin 3 ↪o Fin g} {p p' : Fin 3 → Fin 3 ⊕ Fin 3}
    {y y' : wordTorelli 3} (h : Sum.map T T ∘ p = Sum.map T' T' ∘ p')
    (hy : (tau 3 y).toAdd = wedgeBasis p) (hy' : (tau 3 y').toAdd = wedgeBasis p') :
    windowHom K T y = windowHom K T' y' := by
  classical
  set c : Finset (Fin g) := Finset.univ.image (Sum.elim id id ∘ (Sum.map T T ∘ p))
  set W₀ := c.orderEmbOfFin rfl
  have hsub : ∀ (S : Fin 3 ↪o Fin g) (r : Fin 3 → Fin 3 ⊕ Fin 3),
      Sum.map T T ∘ p = Sum.map S S ∘ r → ∀ i, W₀ i ∈ Set.range S := fun S r e i => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem c rfl i)
    refine ⟨Sum.elim id id (r j), ?_⟩
    rw [← hj, e, Function.comp_apply, Function.comp_apply]
    rcases r j with m | m <;> rfl
  obtain ⟨W, hW⟩ := exists_trans_eq T W₀ (hsub T p rfl)
  obtain ⟨W', hW'⟩ := exists_trans_eq T' W₀ (hsub T' p' h)
  obtain ⟨r, hr⟩ := exists_sumMap_eq W₀ (Sum.map T T ∘ p) fun j => by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨z, hz⟩ := Johnson.tau_surjective (g := c.card) (Multiplicative.ofAdd (wedgeBasis r))
  have e : ∀ (S : Fin 3 ↪o Fin g) (V : Fin c.card ↪o Fin 3) (r' : Fin 3 → Fin 3 ⊕ Fin 3),
      V.trans S = W₀ → Sum.map T T ∘ p = Sum.map S S ∘ r' → r' = Sum.map V V ∘ r := by
    intro S V r' hV e'
    funext j
    refine Sum.map_injective.2 ⟨S.injective, S.injective⟩ ?_
    refine (congrFun e' j).symm.trans ((congrFun hr j).symm.trans ?_)
    rw [← hV, Function.comp_apply, Function.comp_apply, Sum.map_map]
    rfl
  have hz' : (tau c.card z).toAdd = wedgeBasis r := by rw [hz, toAdd_ofAdd]
  rw [D.windowHom_eq_of_subwindow T W (by rw [hy, ← e T W p hW rfl]) hz',
    D.windowHom_eq_of_subwindow T' W' (by rw [hy', ← e T' W' p' hW' h]) hz', hW, hW']

end WindowData

end StableMappingClass.Kernel

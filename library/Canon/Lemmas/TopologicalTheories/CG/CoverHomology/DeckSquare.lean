/-
The square of a self map minus one over two open sets.
-/
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.CyclicCoveringMayerVietoris
import Mathlib.Topology.Homotopy.Lifting

/-!
# A self map that is homotopic to the identity near a subset

Let a self map `τ` of a space keep two open sets `A` and `B` that cover it, and let it be
homotopic to the identity within `B` and within `A ∩ B`.  By Mayer–Vietoris `(τ - 1) ^ 2` moves
every homology class into the image of the homology of `A`.  Deck transformations of a covering
have such homotopies over a set with a loop of self maps whose tracks lift to paths from a point
to its translate.

## Main results

* `FarTopology.CG.exists_sub_one_sub_one_eq`: the two open sets.
* `FarTopology.CG.exists_homotopy_of_loop`: the homotopy in a covering.
* `FarTopology.CG.lift_endpoint_eq_of_joined`: the ends of the lifts along a path.
-/

open CategoryTheory AlgebraicTopology SingularHomology CyclicCovering Set
open scoped unitInterval

noncomputable section

namespace FarTopology.CG

variable {X : Type} [TopologicalSpace X]

/-- The map that a self map induces on a kept subset. -/
def keptMap (τ : C(X, X)) {U : Set X}
    (h : MapsTo τ U U) : C(↥((id : X → X) ⁻¹' U), ↥((id : X → X) ⁻¹' U)) :=
  ⟨fun x => ⟨τ x, h x.2⟩, by fun_prop⟩

/-- A map homotopic to the identity induces the identity. -/
theorem map_eq_self_of_homotopy {U : Set X} (τ : C(X, X)) (h : MapsTo τ U U) (R : C(I × U, U))
    (h₀ : ∀ x, R (0, x) = x) (h₁ : ∀ x, (R (1, x) : X) = τ x) (k : ℕ)
    (x : preimageHomology (id : X → X) U k) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (keptMap τ h))).hom x = x := by
  have hh : (ContinuousMap.id ↥((id : X → X) ⁻¹' U)).Homotopic (keptMap τ h) :=
    ⟨{ toContinuousMap := R, map_zero_left := h₀, map_one_left := fun x => Subtype.ext (h₁ x) }⟩
  have h' := congrArg (fun φ => φ.hom x) (singularHomologyFunctor_map_eq_of_homotopic
    (ModuleCat.of ℤ ℤ) k (f := TopCat.ofHom (ContinuousMap.id ↥((id : X → X) ⁻¹' U)))
    (g := TopCat.ofHom (keptMap τ h)) hh)
  rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply] at h'
  exact h'.symm

/-- **Two open sets.** -/
theorem exists_sub_one_sub_one_eq (τ : C(X, X)) {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = univ) (hτA : MapsTo τ A A) (hτB : MapsTo τ B B) (RB : C(I × B, B))
    (hB₀ : ∀ x, RB (0, x) = x) (hB₁ : ∀ x, (RB (1, x) : X) = τ x)
    (RN : C(I × ↥(A ∩ B), ↥(A ∩ B))) (hN₀ : ∀ x, RN (0, x) = x)
    (hN₁ : ∀ x, (RN (1, x) : X) = τ x) (k : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)) :
    let t : _ →+ _ := (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom τ)).hom.toAddMonoidHom
    ∃ a, (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).map
      (subspaceι A)).hom a = t (t x - x) - (t x - x) := by
  intro t
  let Φ : ∀ {V W : Type} [TopologicalSpace V] [TopologicalSpace W], C(V, W) →
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of V)) →+ (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of W)) :=
    fun g => (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom g)).hom.toAddMonoidHom
  have hcomp : ∀ {U V W : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
      (g : C(U, V)) (g' : C(V, W)) y, Φ g' (Φ g y) = Φ (g'.comp g) y := fun g g' y => by
    simp only [Φ, TopCat.ofHom_comp, Functor.map_comp]
    rfl
  let p : X → X := id
  have hτU : MapsTo τ (A ∪ B) (A ∪ B) := fun y _ => hAB ▸ mem_univ _
  let τU := keptMap τ hτU
  let τA := keptMap τ hτA
  let τN := keptMap τ (hτA.inter_inter hτB)
  let τB := keptMap τ hτB
  let iA : C(↥(p ⁻¹' A), ↥(p ⁻¹' (A ∪ B))) :=
    ContinuousMap.inclusion (preimage_mono subset_union_left)
  let iB : C(↥(p ⁻¹' B), ↥(p ⁻¹' (A ∪ B))) :=
    ContinuousMap.inclusion (preimage_mono subset_union_right)
  let j : C(↥(p ⁻¹' (A ∪ B)), X) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(X, ↥(p ⁻¹' (A ∪ B))) :=
    ⟨fun y => ⟨y, hAB ▸ mem_univ y⟩, continuous_id.subtype_mk _⟩
  obtain ⟨z, rfl⟩ : ∃ z, Φ j z = x := ⟨Φ r x, by
    rw [hcomp, show j.comp r = ContinuousMap.id X from rfl]
    simp only [Φ, TopCat.ofHom_id, CategoryTheory.Functor.map_id]
    rfl⟩
  have ht : ∀ y, t (Φ j y) = Φ j (Φ τU y) := fun y => by
    show Φ τ (Φ j y) = _
    rw [hcomp, hcomp]
    rfl
  have sq := isMayerVietorisSquare_preimage (p := p) continuous_id hA hB
  have hδ : mayerVietorisBoundary (p := p) continuous_id hA hB k (Φ τU z - z) = 0 := by
    have h3 := sq.δ_naturality (ModuleCat.of ℤ ℤ) sq (TopCat.ofHom τN) (TopCat.ofHom τA)
      (TopCat.ofHom τB) (TopCat.ofHom τU) rfl rfl rfl rfl k
    have h4 : mayerVietorisBoundary (p := p) continuous_id hA hB k (Φ τU z) =
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom τN)).hom (mayerVietorisBoundary (p := p) continuous_id hA hB k z) := by
      have h5 := congrArg (fun φ => φ.hom z) h3
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h5
      exact h5.symm
    rw [map_sub, h4, map_eq_self_of_homotopy τ _ RN hN₀ hN₁, sub_self]
  obtain ⟨a, b, hab⟩ := (mayerVietorisBoundary_eq_zero_iff (p := p) continuous_id hA hB k _).1 hδ
  replace hab : Φ iA a - Φ iB b = Φ τU z - z := hab
  have hb : Φ τB b = b := map_eq_self_of_homotopy τ hτB RB hB₀ hB₁ (k + 1) b
  refine ⟨Φ τA a - a, ?_⟩
  show Φ (j.comp iA) (Φ τA a - a) = _
  rw [ht, ← map_sub (Φ j), ← hab, map_sub (Φ j), map_sub t, ht, ht, map_sub (Φ (j.comp iA)), hcomp]
  have eA : Φ ((j.comp iA).comp τA) a = Φ j (Φ τU (Φ iA a)) := by
    rw [hcomp, hcomp]
    rfl
  have eB : Φ j (Φ τU (Φ iB b)) = Φ j (Φ iB b) := by
    rw [hcomp τU j, hcomp]
    calc Φ ((j.comp τU).comp iB) b = Φ (j.comp iB) (Φ τB b) := by rw [hcomp]; rfl
      _ = _ := by rw [hb, hcomp]
  rw [eA, eB, hcomp iA j]
  abel

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] {π : E → Y}

/-- **The homotopy over a loop of maps.**  If every track of a loop `R` of self maps of `W` lifts
to a path from a point to its image under `τ`, the map `τ` is homotopic to the identity within
the part over `W`. -/
theorem exists_homotopy_of_loop (hπ : IsCoveringMap π) (τ : C(E, E)) {W : Set Y} (R : C(I × W, W))
    (h₀ : ∀ w, R (0, w) = w)
    (hlift : ∀ e : ↥(π ⁻¹' W), ∃ γ : C(I, E), γ 0 = e ∧ γ 1 = τ e ∧
      ∀ s, π (γ s) = R (s, ⟨π e, e.2⟩)) :
    ∃ H : C(I × ↥(π ⁻¹' W), ↥(π ⁻¹' W)), (∀ e, H (0, e) = e) ∧ ∀ e, (H (1, e) : E) = τ e := by
  have hc : IsCoveringMap (W.restrictPreimage π) := hπ.restrictPreimage W
  let F : C(I × ↥(π ⁻¹' W), W) := R.comp ⟨fun q => (q.1, W.restrictPreimage π q.2),
    continuous_fst.prodMk (hc.continuous.comp continuous_snd)⟩
  have hF₀ : ∀ e, F (0, e) = W.restrictPreimage π e := fun e => h₀ _
  let L := hc.liftHomotopy F (ContinuousMap.id _) hF₀
  have hL₀ : ∀ e, L (0, e) = e := hc.liftHomotopy_zero F (ContinuousMap.id _) hF₀
  refine ⟨L, hL₀, fun e => ?_⟩
  obtain ⟨γ, hγ₀, hγ₁, hγ⟩ := hlift e
  have h : (fun s => ((L (s, e) : ↥(π ⁻¹' W)) : E)) = γ := by
    refine hπ.eq_of_comp_eq (by fun_prop) γ.continuous (funext fun s => ?_) 0 ?_
    · have h' := congrFun (hc.liftHomotopy_lifts F (ContinuousMap.id _) hF₀) (s, e)
      exact (congrArg Subtype.val h').trans (hγ s).symm
    · exact (congrArg Subtype.val (hL₀ e)).trans hγ₀.symm
  exact (congrFun h 1).trans hγ₁

/-- **One track decides.**  Along a path of base points the ends of the lifts of the tracks move
with the points: if `τ` lies over the base and every lift at one end of the path ends at the
image under `τ` of its start, so does every lift at the other. -/
theorem lift_endpoint_eq_of_joined (hπ : IsCoveringMap π) (τ : C(E, E)) (hτ : ∀ e, π (τ e) = π e)
    {V : Type} [TopologicalSpace V] (F : C(I × V, Y)) (hF : ∀ v, F (1, v) = F (0, v)) {v v' : V}
    (hvv' : Joined v' v) (h : ∀ γ : C(I, E), (∀ s, π (γ s) = F (s, v)) → γ 1 = τ (γ 0))
    (γ : C(I, E)) (hγ : ∀ s, π (γ s) = F (s, v')) : γ 1 = τ (γ 0) := by
  obtain ⟨c⟩ := hvv'
  let start : C(I, Y) := ⟨fun r => F (0, c r), by fun_prop⟩
  have hstart : start 0 = π (γ 0) := by
    rw [hγ]
    exact congrArg (fun z => F (0, z)) c.source
  let a : C(I, E) := hπ.liftPath start (γ 0) hstart
  have ha : ∀ r, π (a r) = F (0, c r) := fun r =>
    congrFun (hπ.liftPath_lifts start (γ 0) hstart) r
  let base : C(I × I, Y) := ⟨fun z => F (z.1, c z.2), by fun_prop⟩
  let G : C(I × I, E) := hπ.liftHomotopy base a fun r => (ha r).symm
  have hG : ∀ z, π (G z) = F (z.1, c z.2) := fun z =>
    congrFun (hπ.liftHomotopy_lifts base a fun r => (ha r).symm) z
  have hG0 : ∀ r, G (0, r) = a r := hπ.liftHomotopy_zero base a fun r => (ha r).symm
  have hside : (fun s => G (s, 0)) = γ := by
    refine hπ.eq_of_comp_eq (by fun_prop) γ.continuous (funext fun s => ?_) 0 ?_
    · show π (G (s, 0)) = π (γ s)
      rw [hG, hγ, c.source]
    · rw [hG0]
      exact hπ.liftPath_zero start (γ 0) hstart
  have hend : (fun r => G (1, r)) = fun r => τ (a r) := by
    refine hπ.eq_of_comp_eq (by fun_prop) (τ.continuous.comp a.continuous)
      (funext fun r => ?_) 1 ?_
    · show π (G (1, r)) = π (τ (a r))
      rw [hG, hτ, ha, hF]
    · rw [← hG0]
      exact h ⟨fun s => G (s, 1), by fun_prop⟩ fun s => by
        show π (G (s, 1)) = F (s, v)
        rw [hG, c.target]
  calc γ 1 = G (1, 0) := (congrFun hside 1).symm
    _ = τ (a 0) := congrFun hend 0
    _ = τ (γ 0) := by rw [← hG0, congrFun hside 0]

end FarTopology.CG

end

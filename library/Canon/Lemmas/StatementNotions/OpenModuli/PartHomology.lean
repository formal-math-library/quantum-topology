/-
Parts of spaces of morphisms with the homology of the whole.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Restrict
import Canon.Lemmas.StatementNotions.OpenModuli.ThickRetract

/-!
# Parts of spaces of morphisms with the homology of the whole

A part of the morphisms between two objects has the homology of all of them if composition with the
ends of two paths that begin at the identities sends all morphisms to it, and composition with the
paths keeps it.

## Main definitions

* `StatementNotions.OpenModuli.OrientedPairing.restrict`: pairings restricted to parts.

## Main results

* `StatementNotions.OpenModuli.OrientedCategory.isHomologyIso_inclusion`
-/

open CategoryTheory Simplicial ChainFactorization Opposite

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet

variable {K : Type u} [CommRing K] {d : ℤ}

namespace OrientedPairing

variable {X Y Z : OrientedSimplicialSet.{u}}

/-- A pairing restricted to parts. -/
def restrict (P : OrientedPairing X Y Z) {A : X.simplices.Subcomplex} {B : Y.simplices.Subcomplex}
    {C : Z.simplices.Subcomplex} {hA hB hC} (h : ∀ {n : ℕ} {a b}, a ∈ A.obj (op ⦋n⦌) →
      b ∈ B.obj (op ⦋n⦌) → P.toFun n a b ∈ C.obj (op ⦋n⦌)) :
    OrientedPairing (X.restrict A hA) (Y.restrict B hB) (Z.restrict C hC) where
  toFun n a b := ⟨P.toFun n a.1 b.1, h a.2 b.2⟩
  map_toFun θ a b := Subtype.ext (P.map_toFun θ a.1 b.1)
  reverse_left n a b := Subtype.ext (P.reverse_left n a.1 b.1)
  reverse_right n a b := Subtype.ext (P.reverse_right n a.1 b.1)
  degree_toFun n a b := P.degree_toFun n a.1 b.1

/-- The product with the end of an edge that begins at a neutral vertex is homotopic to the
identity. -/
theorem cross_sub_mem_range (P : OrientedPairing Y X X) {e : Y.simplices _⦋1⦌}
    (he : Y.degree e = 0) (h : ∀ n (x : X.simplices _⦋n⦌), P.toFun n
      (Y.simplices.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (Y.simplices.δ 1 e)) x = x)
    {x : X.Chains K d} (hx : boundary K d X x = 0) :
    P.cross K d (chain K d (Y.simplices.δ 0 e)) x - x ∈ LinearMap.range (boundary K d X) := by
  have hv : Y.degree (Y.simplices.δ 1 e) = 0 := (Y.degree_map (SimplexCategory.δ 1) e).trans he
  have h1 : P.cross K d (chain K d (Y.simplices.δ 1 e)) = .id := chains_ext fun {n} x =>
    (P.cross_vertex_left _ hv x _).trans (congrArg _ (h n x))
  have h2 := P.boundary_cross_edge (K := K) (d := d) he x
  rw [h1, LinearMap.id_apply, hx, map_zero, add_zero] at h2
  exact ⟨_, h2.symm⟩

end OrientedPairing

namespace OrientedCategory

variable {L : Type u} (S : OrientedCategory L) {α β : OpenBoundary L}

/-- **A part of the morphisms** has the same homology as all of them if it is kept by composition
with edges on both sides that begin at the identities, and composition with their ends sends all
morphisms to it. -/
theorem isHomologyIso_inclusion {A : (S.hom α β).simplices.Subcomplex} {hA}
    {B : (S.hom α α).simplices.Subcomplex}
    (hB : ∀ ⦃n : ℕ⦄, ∀ σ ∈ B.obj (op ⦋n⦌), (S.hom α α).reverse σ ∈ B.obj (op ⦋n⦌))
    {C : (S.hom β β).simplices.Subcomplex}
    (hC : ∀ ⦃n : ℕ⦄, ∀ σ ∈ C.obj (op ⦋n⦌), (S.hom β β).reverse σ ∈ C.obj (op ⦋n⦌))
    (hAB : ∀ {n : ℕ} {a b}, a ∈ B.obj (op ⦋n⦌) → b ∈ A.obj (op ⦋n⦌) →
      (S.comp α α β).toFun n b a ∈ A.obj (op ⦋n⦌))
    (hCA : ∀ {n : ℕ} {a b}, a ∈ C.obj (op ⦋n⦌) → b ∈ A.obj (op ⦋n⦌) →
      (S.comp α β β).toFun n a b ∈ A.obj (op ⦋n⦌))
    {p : (S.hom α α).simplices _⦋1⦌} {q : (S.hom β β).simplices _⦋1⦌} (hpB : p ∈ B.obj (op ⦋1⦌))
    (hqC : q ∈ C.obj (op ⦋1⦌)) (hp : (S.hom α α).simplices.δ 1 p = S.strip 0 (.refl _))
    (hq : (S.hom β β).simplices.δ 1 q = S.strip 0 (.refl _))
    (hp₀ : (S.hom α α).degree ((S.hom α α).simplices.δ 0 p) = 0)
    (hq₀ : (S.hom β β).degree ((S.hom β β).simplices.δ 0 q) = 0)
    (hr : ∀ n σ, (S.between hp₀ hq₀).toFun n σ ∈ A.obj (op ⦋n⦌)) :
    IsHomologyIso (boundary K d ((S.hom α β).restrict A hA)) (boundary K d (S.hom α β))
      (inclusion.mapChains K d) := by
  obtain ⟨r, hr⟩ := OrientedSimplicialSet.Hom.exists_factor (j := inclusion (hA := hA))
    (fun n => Subtype.val_injective) (φ := S.between hp₀ hq₀) fun n σ => ⟨⟨_, hr n σ⟩, rfl⟩
  obtain ⟨H, hH⟩ := S.exists_homotopy_between (K := K) (d := d) hp₀ hq₀ hp rfl hq rfl
  let P := (S.comp α β β).restrict (hA := hC) (hB := hA) (hC := hA) hCA
  let Q := (S.comp α α β).flip.restrict (hA := hB) (hB := hA) (hC := hA) hAB
  let p' : ((S.hom α α).restrict B hB).simplices _⦋1⦌ := ⟨p, hpB⟩
  let q' : ((S.hom β β).restrict C hC).simplices _⦋1⦌ := ⟨q, hqC⟩
  let p₀ := ((S.hom α α).restrict B hB).simplices.δ 0 p'
  let q₀ := ((S.hom β β).restrict C hC).simplices.δ 0 q'
  have hP : ∀ x, r.mapChains K d (inclusion.mapChains K d x) =
      P.cross K d (chain K d q₀) (Q.cross K d (chain K d p₀) x) := fun x =>
    LinearMap.congr_fun (f := r.mapChains K d ∘ₗ inclusion.mapChains K d)
      (g := P.cross K d (chain K d q₀) ∘ₗ Q.cross K d (chain K d p₀)) (chains_ext fun {n} σ => by
        have h1 := Q.cross_vertex_left (K := K) (d := d) p₀ hp₀ σ
          (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
        rw [LinearMap.comp_apply, LinearMap.comp_apply, h1]
        refine Eq.trans ?_ (P.cross_vertex_left q₀ hq₀ _ (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).symm
        rw [Hom.mapChains_chain, Hom.mapChains_chain]
        exact congrArg _ (Subtype.ext (hr n σ.1))) x
  have h1 : ∀ x, boundary K d _ x = 0 → r.mapChains K d (inclusion.mapChains K d x) - x ∈
      LinearMap.range (boundary K d ((S.hom α β).restrict A hA)) := fun x hx => by
    have h2 := Q.cross_sub_mem_range (e := p')
      (((S.hom α α).degree_map (SimplexCategory.δ 0) p).symm.trans hp₀)
      (fun n x => Subtype.ext ?_) hx
    · have h3 := P.cross_sub_mem_range (e := q')
        (((S.hom β β).degree_map (SimplexCategory.δ 0) q).symm.trans hq₀)
        (fun n x => Subtype.ext ?_) (x := Q.cross K d (chain K d p₀) x) ?_
      · rw [hP, ← sub_add_sub_cancel _ (Q.cross K d (chain K d p₀) x)]
        exact add_mem h3 h2
      · exact (congrArg (fun v => (S.comp α β β).toFun n ((S.hom β β).simplices.map _ v) x.1)
          hq).trans (by rw [S.map_strip, S.strip_comp])
      · exact (Q.boundary_cross_vertex hp₀ x).trans (by rw [hx, map_zero])
    · exact (congrArg (fun v => (S.comp α α β).toFun n x.1 ((S.hom α α).simplices.map _ v))
        hp).trans (by rw [S.map_strip, S.comp_strip])
  refine ⟨LinearMap.ext fun x => (inclusion.boundary_mapChains x).symm, fun x hx ⟨w, hw⟩ => ?_,
    fun z hz => ⟨r.mapChains K d z, ?_, ?_⟩⟩
  · have h2 := sub_mem (LinearMap.mem_range.2 ⟨r.mapChains K d w, r.boundary_mapChains w⟩) (h1 x hx)
    rwa [hw, sub_sub_cancel] at h2
  · rw [r.boundary_mapChains, hz, map_zero]
  · have h2 := hH z
    rw [hz, map_zero, add_zero] at h2
    have h3 := (Hom.mapChains_comm (φ' := S.between hp₀ hq₀) (ψ' := .refl _) hr z).trans
      (Hom.mapChains_refl _)
    rw [← neg_mem_iff, neg_sub, h3, h2]
    exact ⟨_, rfl⟩

end OrientedCategory

end StatementNotions.OpenModuli

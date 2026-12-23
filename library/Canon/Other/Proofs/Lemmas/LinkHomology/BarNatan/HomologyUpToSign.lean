import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MovieExistence
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MovieChains
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MovieRedrawing
import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.Homotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.RepresentationMaps
import Canon.Other.Proofs.LinkHomology.BarNatan.Functoriality

/-!
# Maps on homology from maps in `Kob/±h`

If movies have formal maps over the integers and movies of isotopic cobordisms between the same
drawings have formal maps equal up to homotopy and sign, as Bar-Natan's Theorem 4 says, then the
maps on Khovanov homology of representations of one cobordism agree up to sign, over any ring.

## Main definitions

* `LinkHomology.FormalMapsExist`, `LinkHomology.FormalMapsInvariant`: the two clauses used.

## Main results

* `LinkHomology.exists_sign_homologyMap`.
-/

noncomputable section

open Set CategoryTheory

namespace Canon.LinkHomology

open BarNatan LinkCobordism

variable {R : Type*} [CommRing R]

/-- Every movie between drawn diagrams has a formal map. -/
def FormalMapsExist : Prop :=
  ∀ (X Y : DrawnDiagram) (hX : (VirtualTangleDiagram.ofLinkDiagram X.diagram).IsPlanar)
    (hY : (VirtualTangleDiagram.ofLinkDiagram Y.diagram).IsPlanar)
    (T : LinkCobordism X.link Y.link) (J : Movie T 0 X.drawing 1 Y.drawing),
    ∃ φ, J.IsFormalMovieMap ℤ hX hY φ

/-- Formal maps of movies of isotopic cobordisms between the same drawings are equal up to
homotopy and sign. -/
def FormalMapsInvariant : Prop :=
  ∀ (X Y : DrawnDiagram) (hX : (VirtualTangleDiagram.ofLinkDiagram X.diagram).IsPlanar)
    (hY : (VirtualTangleDiagram.ofLinkDiagram Y.diagram).IsPlanar)
    (T T' : LinkCobordism X.link Y.link), T.IsIsotopicRelBoundary T' →
      ∀ (J : Movie T 0 X.drawing 1 Y.drawing) (J' : Movie T' 0 X.drawing 1 Y.drawing) (φ φ' : _),
        J.IsFormalMovieMap ℤ hX hY φ → J'.IsFormalMovieMap ℤ hX hY φ' →
          (toKobUpToSign ℤ).map φ = (toKobUpToSign ℤ).map φ'

variable (hmap : FormalMapsExist) (hiso : FormalMapsInvariant)
include hmap hiso

/-- Chain maps of movies of isotopic cobordisms between the same drawings agree on cycles up to
one sign and boundaries. -/
theorem exists_sign_movieMap {L₀ L₁ : Link} {T T' : LinkCobordism L₀ L₁}
    (hT : T.IsIsotopicRelBoundary T') {D D' : LinkDiagram} {V : D.Drawing L₀}
    {V' : D'.Drawing L₁} {J : Movie T 0 V 1 V'} {J' : Movie T' 0 V 1 V'} {χ χ' : _}
    (hχ : J.IsMovieMap R χ) (hχ' : J'.IsMovieMap R χ') :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ z, khovanovDifferential R D z = 0 →
      χ z - (ε : R) • χ' z ∈ LinearMap.range (khovanovDifferential R D') := by
  have hX := V.isPlanar_ofLinkDiagram
  have hY := V'.isPlanar_ofLinkDiagram
  obtain ⟨φ, hφ⟩ := hmap ⟨L₀, D, V⟩ ⟨L₁, D', V'⟩ hX hY T J
  obtain ⟨φ', hφ'⟩ := hmap ⟨L₀, D, V⟩ ⟨L₁, D', V'⟩ hX hY T' J'
  exact exists_sign_movieMap_of_toKobUpToSign_eq hφ' hφ
    (hiso ⟨L₀, D, V⟩ ⟨L₁, D', V'⟩ hX hY T T' hT J J' φ φ' hφ hφ').symm hχ' hχ

/-- Over any ring the maps on homology of two representations of one cobordism agree up to one
sign in all bidegrees. -/
theorem exists_sign_homologyMap {L₀ L₁ : Link} {S : LinkCobordism L₀ L₁} {D₀ D₁ : LinkDiagram}
    (V₀ : D₀.Drawing L₀) (V₁ : D₁.Drawing L₁) (J J' : S.Representation) {θ θ' : _}
    (hθ : J.IsHomologyMap R V₀ V₁ θ) (hθ' : J'.IsHomologyMap R V₀ V₁ θ') :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i j : ℤ, θ' i j = (ε : R) • θ i j := by
  obtain ⟨T, hST, hT⟩ := S.exists_movie_isotopicRelCollars
    (IsSliceAt.isGenericOver_of_drawing S.slice_zero V₀)
    (IsSliceAt.isGenericOver_of_drawing S.slice_one V₁)
  obtain ⟨φ₀, hφ₀⟩ := hT.exists_movie_maps (R := R) V₀ V₁
  have main : ∀ (K : S.Representation) η, K.IsHomologyMap R V₀ V₁ η →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (i j : ℤ) (v : khovanovCycles R D₀ i j),
        ∃ w : khovanovCycles R D₁ i (j + eulerCharacteristic S.carrier),
          η i j (Submodule.Quotient.mk v) = Submodule.Quotient.mk w ∧
            w.1 - (ε : R) • φ₀ v.1 ∈ LinearMap.range (khovanovDifferential R D₁) := by
    intro K η hη
    obtain ⟨e₀, e₁, φ, he₀, he₁, hφ, hmk⟩ := hη
    obtain ⟨f, hf⟩ := K.firstDrawing.exists_isMatched V₀
    obtain ⟨M, hM⟩ := hφ₀ K.firstDrawing K.lastDrawing f e₁ hf he₁
    obtain ⟨ε, hε, h⟩ := exists_sign_movieMap hmap hiso
      (K.isotopic.symm.trans hST.isIsotopicRelBoundary) hφ hM
    refine ⟨ε, hε, fun i j v => ?_⟩
    obtain ⟨w, hw, hwη⟩ := hmk i j v
    have hd₀ : IsKhovanovChainMap R D₀ K.first 0 (relabelChains R e₀) :=
      isKhovanovChainMap_relabelChains e₀ V₀.isPlanar K.firstDrawing.isPlanar
    have hd₁ : IsKhovanovChainMap R D₁ K.last 0 (relabelChains R e₁) :=
      isKhovanovChainMap_relabelChains e₁ V₁.isPlanar K.lastDrawing.isPlanar
    obtain ⟨x, hx⟩ := h (relabelChains R e₀ v.1) (by
      rw [hd₀.differential_apply, LinearMap.mem_ker.1 v.2.2, map_zero])
    refine ⟨w, hwη, (relabelEquiv (R := R) e₁).symm x, (relabelEquiv (R := R) e₁).injective ?_⟩
    rw [relabelEquiv_apply, relabelEquiv_apply, ← hd₁.differential_apply, ← relabelEquiv_apply,
      LinearEquiv.apply_symm_apply, hx, ← hw, map_sub, map_smul]
    simp only [LinearMap.comp_apply, LinkDiagram.Drawing.relabelChains_relabelChains_self he₀ hf]
  obtain ⟨a, ha, h⟩ := main J θ hθ
  obtain ⟨b, hb, h'⟩ := main J' θ' hθ'
  refine ⟨b * a, by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp,
    fun i j => LinearMap.ext fun c => ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨w, hw, hr⟩ := h i j v
  obtain ⟨w', hw', hr'⟩ := h' i j v
  rw [LinearMap.smul_apply, hw, hw', ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  refine mem_khovanovBoundaries_of_mem_range V₁.isPlanar ?_
    (Submodule.sub_mem _ w'.2 (Submodule.smul_mem _ _ w.2)).1
  have haa : (a : R) * a = 1 := by rcases ha with h | h <;> simp [h]
  have e : w'.1 - ((b * a : ℤ) : R) • w.1 = (w'.1 - (b : R) • φ₀ v.1) -
      ((b : R) * a) • (w.1 - (a : R) • φ₀ v.1) := by
    push_cast
    simp only [smul_sub, smul_smul, mul_assoc, haa, mul_one]
    abel
  show w'.1 - ((b * a : ℤ) : R) • w.1 ∈ _
  rw [e]
  exact sub_mem hr' (Submodule.smul_mem _ _ hr)

end Canon.LinkHomology

end

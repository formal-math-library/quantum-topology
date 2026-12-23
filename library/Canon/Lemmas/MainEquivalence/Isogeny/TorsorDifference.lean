import Canon.Lemmas.MainEquivalence.Torsors.FibreProduct
import Canon.MainEquivalence.TorsorTwist

/-!
# Torsors with the same induced torsor

Let `π : G ⟶ G'` be a quotient of groups by a central subgroup `F`. An isomorphism of the torsors
of `G'` induced from two torsors `P`, `P'` of `G` comes from an isomorphism of `P'` with the twist
of `P` by a torsor of `F`, and this torsor is unique up to isomorphism. It comes from the pairs of
points of `P` and `P'` with the same image, which are a torsor of `G × F`.

## Main results

* `SatakeTheory.MainEquivalence.exists_pairs`: the torsor of pairs.
* `SatakeTheory.MainEquivalence.exists_twist_hom`: torsors with the same induced torsor are twists.
* `SatakeTheory.MainEquivalence.nonempty_hom_of_twist_hom`: the twisting torsor is unique.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor LanglandsTheory.BunPicard
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {B : Scheme.{u}} {F G G' : Over B} [GrpObj F] [GrpObj G] [GrpObj G'] {π : G ⟶ G'}
  {Y : Over B} {P P' : SchemeTorsor G Y} {j : F ⟶ G} [IsMonHom j]
  (hj : SchemeTorsor.IsCentralPoint j) [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom]
  [LocallyOfFinitePresentation G'.hom] [Flat π.left] [Surjective π.left]
  [LocallyOfFinitePresentation π.left]
  (hπ : IsPullback (centralMul j) (fst G F) π π) {n : (inducedAlong π P).Hom (inducedAlong π P')}

include hj hπ

/-- The pairs of points with the same image, for a map of induced torsors. -/
theorem exists_pairs :
    ∃ (Z : SchemeTorsor (G ⊗ F) Y) (p : Z.tot ⟶ P.tot) (q : Z.tot ⟶ P'.tot),
      IsPullback p q (toInducedAlong π P ≫ n.hom) (toInducedAlong π P') ∧ p ≫ P.proj = Z.proj ∧
        Z.act ≫ p = lift (fst _ _ ≫ p) (snd _ _ ≫ fst G F) ≫ P.act ∧
          Z.act ≫ q = lift (fst _ _ ≫ q) (snd _ _ ≫ centralMul j) ≫ P'.act :=
  have := isMonHom_centralMul hj
  exists_fibreProduct hπ.flip
    (by rw [reassoc_of% act_toInducedAlong, n.act_hom, comp_lift_assoc]; simp)
    (act_toInducedAlong π P') (by simp) (by simp)

variable [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- **Torsors with the same induced torsor are twists of each other** by a torsor of the kernel. -/
theorem exists_twist_hom [IsAffineHom F.hom] [Flat F.hom] [LocallyOfFinitePresentation F.hom] :
    haveI := isMonHom_centralMul hj
    ∃ (ξ : SchemeTorsor F Y) (g : (twist (centralMul j) P ξ).Hom P'),
      toInducedAlong (centralMul j) (P.prod ξ) ≫ g.hom ≫ toInducedAlong π P' =
        P.prodFst ξ ≫ toInducedAlong π P ≫ n.hom := by
  have := isMonHom_centralMul hj
  obtain ⟨Z, p, q, hZ, hp, hpa, hqa⟩ := exists_pairs hj hπ (n := n)
  have hq : q ≫ P'.proj = Z.proj := by
    rw [← toInducedAlong_proj π P', ← hZ.w_assoc, Category.assoc, n.hom_proj, toInducedAlong_proj,
      hp]
  let ξ := inducedAlong (snd G F) Z
  let φ : Z ⟶ P.prod ξ :=
    { hom := (P.isPullback_prodFst ξ).lift p (toInducedAlong (snd G F) Z) (by simp [hp, ξ])
      hom_proj := by rw [prod_proj, IsPullback.lift_fst_assoc, hp]
      act_hom := by
        apply (P.isPullback_prodFst ξ).hom_ext
        · simp [act_prodFst, hpa]
        · simp [act_prodSnd, act_toInducedAlong, ξ] }
  have hφ : φ.hom ≫ P.prodFst ξ = p := IsPullback.lift_fst _ _ _ _
  have hφ' : (inv φ).hom ≫ φ.hom = 𝟙 _ := by rw [← comp_hom, IsIso.inv_hom_id, id_hom]
  obtain ⟨g, ⟨hg, hg₁, hg₂⟩, -⟩ := existsUnique_induced_desc (centralMul j)
    (toInducedAlong (centralMul j) (P.prod ξ)) (toInducedAlong_proj _ _) (act_toInducedAlong _ _)
    (q := 𝟙 Y) (F := P') ((inv φ).hom ≫ q) (by simp [hq])
    (by rw [reassoc_of% (inv φ).act_hom, hqa, comp_lift_assoc]; simp)
  refine ⟨ξ, ⟨g, hg₁.trans (Category.comp_id _), hg₂⟩, ?_⟩
  rw [reassoc_of% hg, ← hZ.w, ← hφ, Category.assoc, reassoc_of% hφ']

/-- The torsor by which two torsors with the same induced torsor differ is unique. -/
theorem nonempty_hom_of_twist_hom {ξ ξ' : SchemeTorsor F Y} :
    haveI := isMonHom_centralMul hj
    ∀ {g : (twist (centralMul j) P ξ).Hom P'} {g' : (twist (centralMul j) P ξ').Hom P'},
      toInducedAlong (centralMul j) (P.prod ξ) ≫ g.hom ≫ toInducedAlong π P' =
        P.prodFst ξ ≫ toInducedAlong π P ≫ n.hom →
      toInducedAlong (centralMul j) (P.prod ξ') ≫ g'.hom ≫ toInducedAlong π P' =
        P.prodFst ξ' ≫ toInducedAlong π P ≫ n.hom → Nonempty (ξ.Hom ξ') := by
  have := isMonHom_centralMul hj
  intro g g' h h'
  obtain ⟨Z, p, q, hZ, hp, hpa, hqa⟩ := exists_pairs hj hπ (n := n)
  have key {ζ : SchemeTorsor F Y} {l : (twist (centralMul j) P ζ).Hom P'}
      (hl : toInducedAlong (centralMul j) (P.prod ζ) ≫ l.hom ≫ toInducedAlong π P' =
        P.prodFst ζ ≫ toInducedAlong π P ≫ n.hom) : P.prod ζ ⟶ Z :=
    { hom := hZ.lift (P.prodFst ζ) (toInducedAlong (centralMul j) (P.prod ζ) ≫ l.hom)
        (by rw [Category.assoc, hl])
      hom_proj := by rw [← hp, hZ.lift_fst_assoc, prod_proj]
      act_hom := by
        apply hZ.hom_ext
        · simp [act_prodFst, hpa]
        · simp [reassoc_of% act_toInducedAlong, l.act_hom, hqa, comp_lift_assoc] }
  let θ := key h ≫ inv (key h')
  obtain ⟨m, ⟨-, hm₁, hm₂⟩, -⟩ := existsUnique_induced_desc (snd G F) (P.prodSnd ξ)
    (by rw [prod_proj, (P.isPullback_prodFst ξ).w]) (P.act_prodSnd ξ) (q := 𝟙 Y) (F := ξ')
    (θ.hom ≫ P.prodSnd ξ')
    (by rw [Category.assoc, ← (P.isPullback_prodFst ξ').w, ← prod_proj, θ.hom_proj,
      Category.comp_id])
    (by rw [reassoc_of% θ.act_hom, act_prodSnd, comp_lift_assoc]; simp)
  exact ⟨⟨m, hm₁.trans (Category.comp_id _), hm₂⟩⟩

end SatakeTheory.MainEquivalence

end

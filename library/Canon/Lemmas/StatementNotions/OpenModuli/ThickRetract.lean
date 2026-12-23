/-
Composition with the ends of paths of endomorphisms.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OrientedFunctor

/-!
# Composition with the ends of paths

If edges in the spaces of endomorphisms of two boundary types begin at the identities, composition
with their ends on both sides is homotopic to the identity on chains.

## Main definitions

* `StatementNotions.OpenModuli.OrientedCategory.between`: composition with vertices on both sides.

## Main results

* `StatementNotions.OpenModuli.OrientedCategory.exists_homotopy_between`
* `StatementNotions.OpenModuli.isHomologyIso_of_homotopyRetract`
* `StatementNotions.OpenModuli.OrientedCategory.Hom.isHomologyIso_of_between`
-/

open CategoryTheory Simplicial ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet

/-- A map that is a retract of a quasi-isomorphism up to boundaries is a quasi-isomorphism. -/
theorem isHomologyIso_of_homotopyRetract {R : Type*} [CommRing R] {A B A' B' : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup A'] [Module R A']
    [AddCommGroup B'] [Module R B'] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dA' : A' →ₗ[R] A'}
    {dB' : B' →ₗ[R] B'} {f : A →ₗ[R] B} {f' : A' →ₗ[R] B'} (hf : f ∘ₗ dA = dB ∘ₗ f)
    (i : A' →ₗ[R] A) (r : A →ₗ[R] A') (j : B' →ₗ[R] B) (s : B →ₗ[R] B')
    (hi : ∀ x, i (dA' x) = dA (i x))
    (hr : ∀ x, r (dA x) = dA' (r x)) (hj : ∀ y, j (dB' y) = dB (j y))
    (hs : ∀ y, s (dB y) = dB' (s y)) (hir : ∀ x, dA x = 0 → i (r x) - x ∈ LinearMap.range dA)
    (hjs : ∀ y, dB y = 0 → j (s y) - y ∈ LinearMap.range dB)
    (hij : ∀ x, dA' x = 0 → f (i x) - j (f' x) ∈ LinearMap.range dB)
    (hrs : ∀ x, dA x = 0 → f' (r x) - s (f x) ∈ LinearMap.range dB')
    (h : IsHomologyIso dA' dB' f') : IsHomologyIso dA dB f := by
  refine ⟨hf, fun x hx ⟨w, hw⟩ => ?_, fun z hz => ?_⟩
  · obtain ⟨a, ha⟩ := h.2.1 (r x) (by rw [← hr, hx, map_zero]) (by
      have h1 := add_mem (hrs x hx) ⟨s w, (hs w).symm⟩
      rwa [hw, sub_add_cancel] at h1)
    have h2 := sub_mem (LinearMap.mem_range.2 ⟨i a, (hi a).symm⟩) (hir x hx)
    rwa [ha, sub_sub_cancel] at h2
  · obtain ⟨a, ha, c, hc⟩ := h.2.2 (s z) (by rw [← hs, hz, map_zero])
    refine ⟨i a, by rw [← hi, ha, map_zero], ?_⟩
    have h1 := sub_mem (sub_mem (LinearMap.mem_range.2 ⟨j c, (hj c).symm⟩) (hjs z hz)) (hij a ha)
    rw [hc, map_sub] at h1
    convert h1 using 1
    abel

variable {K : Type u} [CommRing K] {d : ℤ}

namespace OrientedSimplicialSet.Hom

variable {X Y Y' Z : OrientedSimplicialSet.{u}}

/-- A map with values in the image of an injective map factors through it. -/
theorem exists_factor {j : Y.Hom Z} (hj : ∀ n, Function.Injective (j.toFun n)) {φ : X.Hom Z}
    (h : ∀ n σ, φ.toFun n σ ∈ Set.range (j.toFun n)) :
    ∃ s : X.Hom Y, ∀ n σ, j.toFun n (s.toFun n σ) = φ.toFun n σ := by
  choose s hs using h
  exact ⟨
    { toFun := s
      map_toFun := fun θ σ => hj _ (by rw [← j.map_toFun, hs, hs, φ.map_toFun])
      reverse_toFun := fun n σ => hj _ (by rw [← j.reverse_toFun, hs, hs, φ.reverse_toFun])
      degree_toFun := fun n σ => by rw [← j.degree_toFun, hs, φ.degree_toFun] }, hs⟩

/-- Maps that commute on simplices commute on chains. -/
theorem mapChains_comm {φ : X.Hom Y} {ψ : Y.Hom Z} {φ' : X.Hom Y'} {ψ' : Y'.Hom Z}
    (h : ∀ n σ, ψ.toFun n (φ.toFun n σ) = ψ'.toFun n (φ'.toFun n σ)) (x : X.Chains K d) :
    ψ.mapChains K d (φ.mapChains K d x) = ψ'.mapChains K d (φ'.mapChains K d x) :=
  LinearMap.congr_fun (f := ψ.mapChains K d ∘ₗ φ.mapChains K d)
    (g := ψ'.mapChains K d ∘ₗ φ'.mapChains K d) (chains_ext fun σ => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, mapChains_chain, mapChains_chain,
        mapChains_chain, mapChains_chain, h]) x

end OrientedSimplicialSet.Hom

namespace OrientedPairing

variable {X Y Z : OrientedSimplicialSet.{u}} (P : OrientedPairing X Y Z)

/-- The pairing with its arguments exchanged. -/
def flip : OrientedPairing Y X Z where
  toFun n b a := P.toFun n a b
  map_toFun θ b a := P.map_toFun θ a b
  reverse_left n b a := P.reverse_right n a b
  reverse_right n b a := P.reverse_left n a b
  degree_toFun n b a := (P.degree_toFun n a b).trans (add_comm _ _)

/-- The product with a vertex of degree `0` is a chain map. -/
theorem boundary_cross_vertex {v : X.simplices _⦋0⦌} (hv : X.degree v = 0) (y : Y.Chains K d) :
    boundary K d Z (P.cross K d (chain K d v) y) =
      P.cross K d (chain K d v) (boundary K d Y y) := by
  rw [P.boundary_cross (chain_mem v), boundary_chain_zero, hv]
  simp

/-- The products with the ends of an edge of degree `0` are homotopic. -/
theorem boundary_cross_edge {e : X.simplices _⦋1⦌} (he : X.degree e = 0) (y : Y.Chains K d) :
    P.cross K d (chain K d (X.simplices.δ 0 e)) y - P.cross K d (chain K d (X.simplices.δ 1 e)) y =
      boundary K d Z (P.cross K d (chain K d e) y) +
        P.cross K d (chain K d e) (boundary K d Y y) := by
  have h := P.boundary_cross (chain_mem (K := K) (d := d) e) y
  rw [boundary_chain, faceSum, Fin.sum_univ_two, he] at h
  rw [h]
  simp [sub_eq_add_neg]

end OrientedPairing

namespace OrientedCategory

variable {L : Type u} (S : OrientedCategory L) {α β : OpenBoundary L}

/-- Composition with vertices of degree `0` on both sides. -/
def between {p : (S.hom α α).simplices _⦋0⦌} {q : (S.hom β β).simplices _⦋0⦌}
    (hp : (S.hom α α).degree p = 0) (hq : (S.hom β β).degree q = 0) :
    (S.hom α β).Hom (S.hom α β) where
  toFun n x := (S.comp α β β).toFun n
    ((S.hom β β).simplices.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op q)
    ((S.comp α α β).toFun n x
      ((S.hom α α).simplices.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op p))
  map_toFun θ x := by
    rw [OrientedPairing.map_toFun, OrientedPairing.map_toFun, ← Functor.map_comp_apply,
      ← Functor.map_comp_apply]
    rfl
  reverse_toFun n x := by
    rw [OrientedPairing.reverse_left, OrientedPairing.reverse_right]
  degree_toFun n x := by
    rw [OrientedPairing.degree_toFun, OrientedPairing.degree_toFun,
      OrientedSimplicialSet.degree_map, OrientedSimplicialSet.degree_map, hp, hq, zero_add,
      add_zero]

/-- **Composition with vertices** that edges join to the identities is homotopic to the identity. -/
theorem exists_homotopy_between {p₁ : (S.hom α α).simplices _⦋0⦌} {q₁ : (S.hom β β).simplices _⦋0⦌}
    (hp₁ : (S.hom α α).degree p₁ = 0) (hq₁ : (S.hom β β).degree q₁ = 0)
    {p : (S.hom α α).simplices _⦋1⦌} {q : (S.hom β β).simplices _⦋1⦌}
    (hp : (S.hom α α).simplices.δ 1 p = S.strip 0 (.refl _))
    (hp' : (S.hom α α).simplices.δ 0 p = p₁)
    (hq : (S.hom β β).simplices.δ 1 q = S.strip 0 (.refl _))
    (hq' : (S.hom β β).simplices.δ 0 q = q₁) :
    ∃ h : (S.hom α β).Chains K d →ₗ[K] (S.hom α β).Chains K d, ∀ x,
      (S.between hp₁ hq₁).mapChains K d x - x = boundary K d _ (h x) + h (boundary K d _ x) := by
  have hdp : (S.hom α α).degree p = 0 :=
    ((S.hom α α).degree_map (SimplexCategory.δ 0) p).symm.trans ((congrArg _ hp').trans hp₁)
  have hdq : (S.hom β β).degree q = 0 :=
    ((S.hom β β).degree_map (SimplexCategory.δ 0) q).symm.trans ((congrArg _ hq').trans hq₁)
  let P := S.comp α β β
  let Q := (S.comp α α β).flip
  let a := P.cross K d (chain K d q₁)
  let b := Q.cross K d (chain K d p₁)
  have hv : ∀ {X Y Z : OrientedSimplicialSet.{u}} (P : OrientedPairing X Y Z)
      {v : X.simplices _⦋0⦌}, X.degree v = 0 → ∀ {n : ℕ} (x : Y.simplices _⦋n⦌),
        P.cross K d (chain K d v) (chain K d x) = chain K d (P.toFun n
          (X.simplices.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v) x) := fun P _ hv _ x =>
    P.cross_vertex_left _ hv x _
  have hab : (S.between hp₁ hq₁).mapChains K d = a ∘ₗ b := chains_ext fun x => by
    rw [Hom.mapChains_chain, LinearMap.comp_apply, hv Q hp₁, hv P hq₁]
    rfl
  have hP : P.cross K d (S.stripChain K d (.refl _)) = .id := chains_ext fun x => by
    rw [stripChain, hv P (S.degree_strip 0 _), S.map_strip, S.strip_comp, LinearMap.id_apply]
  have hQ : Q.cross K d (S.stripChain K d (.refl _)) = .id := chains_ext fun x => by
    rw [stripChain, hv Q (S.degree_strip 0 _), S.map_strip, LinearMap.id_apply]
    exact congrArg _ (S.comp_strip _ x)
  have ha : ∀ x, boundary K d _ (a x) = a (boundary K d _ x) := P.boundary_cross_vertex hq₁
  refine ⟨a ∘ₗ Q.cross K d (chain K d p) + P.cross K d (chain K d q), fun x => ?_⟩
  have h1 := P.boundary_cross_edge (K := K) (d := d) hdq x
  have h2 := congrArg a (Q.boundary_cross_edge (K := K) (d := d) hdp x)
  rw [hq, hq', ← stripChain, hP] at h1
  rw [hp, hp', ← stripChain, hQ, map_sub, map_add, ← ha] at h2
  rw [hab]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.id_apply] at *
  rw [← sub_add_sub_cancel _ (a x), h1, h2]
  abel

namespace Hom

variable {S} {S' : OrientedCategory L} (F : S.Hom S')

theorem map_between {p : (S.hom α α).simplices _⦋0⦌} {q : (S.hom β β).simplices _⦋0⦌}
    (hp : (S.hom α α).degree p = 0) (hq : (S.hom β β).degree q = 0) {n : ℕ}
    (σ : (S.hom α β).simplices _⦋n⦌) :
    (F.map α β).toFun n ((S.between hp hq).toFun n σ) =
      (S'.between (((F.map α α).degree_toFun 0 p).trans hp)
        (((F.map β β).degree_toFun 0 q).trans hq)).toFun n ((F.map α β).toFun n σ) := by
  refine (F.map_comp n _ _).trans ?_
  refine congrArg₂ _ ((F.map β β).map_toFun _ q).symm ((F.map_comp n _ _).trans ?_)
  exact congrArg _ ((F.map α α).map_toFun _ p).symm

/-- **A surjective map of categories** is a homology isomorphism if it restricts to one from a part
that contains all composites with vertices which edges join to the identities. -/
theorem isHomologyIso_of_between (hF : ∀ n, Function.Surjective ((F.map α β).toFun n))
    {X Y : OrientedSimplicialSet.{u}} {i : X.Hom (S.hom α β)} {j : Y.Hom (S'.hom α β)}
    (hi : ∀ n, Function.Injective (i.toFun n)) (hj : ∀ n, Function.Injective (j.toFun n))
    {f : X.Hom Y} (hf : ∀ n σ, (F.map α β).toFun n (i.toFun n σ) = j.toFun n (f.toFun n σ))
    {p : (S.hom α α).simplices _⦋1⦌} {q : (S.hom β β).simplices _⦋1⦌}
    (hp : (S.hom α α).simplices.δ 1 p = S.strip 0 (.refl _))
    (hq : (S.hom β β).simplices.δ 1 q = S.strip 0 (.refl _))
    (hp₀ : (S.hom α α).degree ((S.hom α α).simplices.δ 0 p) = 0)
    (hq₀ : (S.hom β β).degree ((S.hom β β).simplices.δ 0 q) = 0)
    (hr : ∀ n σ, (S.between hp₀ hq₀).toFun n σ ∈ Set.range (i.toFun n))
    (h : IsHomologyIso (boundary K d X) (boundary K d Y) (f.mapChains K d)) :
    IsHomologyIso (boundary K d (S.hom α β)) (boundary K d (S'.hom α β))
      ((F.map α β).mapChains K d) := by
  have hp₁ := ((F.map α α).degree_toFun 0 _).trans hp₀
  have hq₁ := ((F.map β β).degree_toFun 0 _).trans hq₀
  obtain ⟨r, hr⟩ := OrientedSimplicialSet.Hom.exists_factor hi hr
  obtain ⟨s, hs⟩ := OrientedSimplicialSet.Hom.exists_factor hj (φ := S'.between hp₁ hq₁)
    fun n τ => by
      obtain ⟨σ, rfl⟩ := hF n τ
      exact ⟨f.toFun n (r.toFun n σ), by rw [← hf, hr, F.map_between hp₀ hq₀]⟩
  obtain ⟨H, hH⟩ := S.exists_homotopy_between (K := K) (d := d) hp₀ hq₀ hp rfl hq rfl
  obtain ⟨H', hH'⟩ := S'.exists_homotopy_between (K := K) (d := d) hp₁ hq₁
    (((F.map α α).map_toFun _ p).trans ((congrArg _ hp).trans (F.map_strip 0 _)))
    ((F.map α α).map_toFun _ p)
    (((F.map β β).map_toFun _ q).trans ((congrArg _ hq).trans (F.map_strip 0 _)))
    ((F.map β β).map_toFun _ q)
  refine isHomologyIso_of_homotopyRetract
    (LinearMap.ext fun x => ((F.map α β).boundary_mapChains x).symm) (i.mapChains K d)
    (r.mapChains K d) (j.mapChains K d) (s.mapChains K d)
    (fun x => (i.boundary_mapChains x).symm) (fun x => (r.boundary_mapChains x).symm)
    (fun x => (j.boundary_mapChains x).symm) (fun x => (s.boundary_mapChains x).symm)
    (fun x hx => ⟨H x, ?_⟩) (fun x hx => ⟨H' x, ?_⟩) (fun x _ => ?_) (fun x _ => ?_) h
  · have h1 := hH x
    rw [hx, map_zero, add_zero] at h1
    rw [← h1, ← Hom.mapChains_refl (Hom.mapChains K d _ x)]
    exact congrArg (· - x) (Hom.mapChains_comm (φ' := S.between hp₀ hq₀) (ψ' := .refl _) hr x).symm
  · have h1 := hH' x
    rw [hx, map_zero, add_zero] at h1
    rw [← h1, ← Hom.mapChains_refl (Hom.mapChains K d _ x)]
    exact congrArg (· - x) (Hom.mapChains_comm (ψ' := .refl _) hs x).symm
  · rw [Hom.mapChains_comm hf, sub_self]
    exact zero_mem _
  · rw [Hom.mapChains_comm (φ := r) (ψ := f) (φ' := F.map α β) (ψ' := s) fun n σ => hj n ?_,
      sub_self]
    · exact zero_mem _
    · rw [← hf, hr, hs, F.map_between hp₀ hq₀]

end Hom

end OrientedCategory

end StatementNotions.OpenModuli

end

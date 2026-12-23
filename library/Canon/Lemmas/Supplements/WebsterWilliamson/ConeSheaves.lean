import Canon.Lemmas.Supplements.WebsterWilliamson.ConeCocycles
import Canon.Lemmas.Supplements.WebsterWilliamson.StalkCocycles
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocalEquivalence

/-!
# Cohomology sheaves of the complement of a cone

Let the zeros of the function `c` on the space of a quotient stack look like a cone near every
point. The sheaves of the torsion classes on the open parts where `c` is invertible have stalks that
finitely many sections represent, if the complements of the cones have finitely many torsion
classes. The sheaves vanish, if these complements have no torsion classes.

## Main definitions

* `Supplements.WebsterWilliamson.OpenCochains`: a short complex of the sheaves of torsion cochains
  on the open parts.

## Main results

* `Supplements.WebsterWilliamson.OpenCochains.hasStalkSections`
* `Supplements.WebsterWilliamson.OpenCochains.exact`
-/

open CategoryTheory Limits Opposite WebsterWilliamson QuotientStack QuotientStack.LisseEtale
  QuotientStack.GeometricPoint StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
  Supplements.EtaleCohomology
open scoped TensorProduct

noncomputable section

namespace Supplements.WebsterWilliamson

/-- Functions `y` on an algebra give a homomorphism from the localisation of the polynomial ring at
`g`, if `g` is invertible at `y`. -/
theorem exists_algHom_away {k F ι R B : Type} [Field k] [Field F] [Algebra k F] [CommRing R]
    [Algebra k R] [Algebra F R] [IsScalarTower k F R] [CommRing B] [Algebra k B] [Algebra R B]
    [IsScalarTower k R B] {g : MvPolynomial ι k} {y : ι → R}
    (h : IsUnit (algebraMap R B (MvPolynomial.aeval y g))) :
    ∃ φ : Localization.Away (g.map (algebraMap k F)) →ₐ[k] B,
      (∀ r : F, φ (algebraMap F _ r) = algebraMap R B (algebraMap F R r)) ∧
        ∀ i, φ (algebraMap (MvPolynomial ι F) _ (.X i)) = algebraMap R B (y i) := by
  let ψ : MvPolynomial ι F →ₐ[k] B :=
    (IsScalarTower.toAlgHom k R B).comp ((MvPolynomial.aeval (R := F) y).restrictScalars k)
  have hψ : ψ (g.map (algebraMap k F)) = algebraMap R B (MvPolynomial.aeval y g) :=
    congr_arg (algebraMap R B) (MvPolynomial.aeval_map_algebraMap F y g)
  obtain ⟨φ, hφ⟩ := exists_algHom_of_away (A' := Localization.Away (g.map (algebraMap k F)))
    (g.map (algebraMap k F)) (f := ψ) (hψ ▸ h)
  refine ⟨φ, fun r ↦ ?_, fun i ↦ ?_⟩
  · refine (hφ (.C r)).trans (congr_arg (algebraMap R B) ?_)
    exact MvPolynomial.aeval_C y r
  · exact (hφ (.X i)).trans (congr_arg (algebraMap R B) (MvPolynomial.aeval_X y i))

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R]

/-- A short complex of sheaves whose middle sections are the `N`-torsion elements of degree `n` on
the open parts where `c` is invertible, with their cocycles and coboundaries. -/
structure OpenCochains (c : SemiInvariant S) (J : UnitsResolution.{0, 0} k) (N n : ℕ)
    (X : ShortComplex (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))) where
  /-- The functions on the open parts. -/
  ring (p : LisseEtale S F) : Type
  [commRing (p : LisseEtale S F) : CommRing (ring p)]
  [algebra (p : LisseEtale S F) : Algebra k (ring p)]
  [algebra' (p : LisseEtale S F) : Algebra p.ring (ring p)]
  [isScalarTower (p : LisseEtale S F) : IsScalarTower k p.ring (ring p)]
  [isLocalization (p : LisseEtale S F) : IsLocalization.Away (c.value p.point) (ring p)]
  /-- The restriction of functions. -/
  map {p q : LisseEtale S F} (f : q ⟶ p) : ring p →ₐ[k] ring q
  map_algebraMap {p q : LisseEtale S F} (f : q ⟶ p) (x : p.ring) :
    map f (algebraMap p.ring (ring p) x) = algebraMap q.ring (ring q) (f.algHom x)
  /-- The torsion element of a section. -/
  val (p : LisseEtale S F) : X.X₂.obj.obj (op p) →+ J.obj n (ring p)
  smul_eq_zero_iff (p : LisseEtale S F) {x : J.obj n (ring p)} : N • x = 0 ↔ ∃ s, val p s = x
  exists_val_smul (p : LisseEtale S F) (a : R) (s : X.X₂.obj.obj (op p)) :
    ∃ m : ℕ, val p (a • s) = m • val p s
  val_map {p q : LisseEtale S F} (f : q ⟶ p) (s : X.X₂.obj.obj (op p)) :
    val q (X.X₂.obj.map f.op s) = J.map n (map f) (val p s)
  isCocycle_iff (p : LisseEtale S F) {s : X.X₂.obj.obj (op p)} :
    X.g.hom.app _ s = 0 ↔ J.d n _ (val p s) = 0
  isBoundary_iff (p : LisseEtale S F) {s : X.X₂.obj.obj (op p)} :
    (∃ y, X.f.hom.app _ y = s) ↔ J.IsTorsionBoundary N n (val p s)

namespace OpenCochains

attribute [local instance] commRing algebra algebra' isScalarTower isLocalization

variable {c : SemiInvariant S} {J : UnitsResolution.{0, 0} k} {N n : ℕ}
  {X : ShortComplex (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))}
  (D : OpenCochains c J N n X) (M : ConeModel c)

/-- The functions on a scheme as an algebra over `F`. -/
@[reducible] def algebraRing (p : LisseEtale S F) : Algebra F p.ring :=
  p.structureMap.toRingHom.toAlgebra

attribute [local instance] algebraRing

/-- The field `k` acts on the functions through `F`. -/
theorem isScalarTower_ring (p : LisseEtale S F) : IsScalarTower k F p.ring :=
  .of_algebraMap_eq fun c ↦ (p.structureMap.commutes c).symm

/-- The homomorphisms that restrict functions from the complement of a cone to an open part. -/
def IsRestriction {q : LisseEtale S F} (α : M.complement F →ₐ[k] D.ring q) : Prop :=
  (∀ r : F, α (algebraMap F _ r) = algebraMap q.ring (D.ring q) (algebraMap F q.ring r)) ∧
    ∀ i, α (algebraMap (MvPolynomial M.ι F) _ (.X i)) =
      algebraMap q.ring (D.ring q) (M.z _ q.point i)

variable {M} in
/-- The functions restrict from the complement of a cone to the open parts where the cone describes
`c`. -/
theorem exists_isRestriction {q : LisseEtale S F} (hq : IsUnit (M.a _ q.point)) :
    ∃ α, D.IsRestriction M (q := q) α := by
  have := isScalarTower_ring q
  exact exists_algHom_away (((M.associated hq).map (algebraMap q.ring (D.ring q))).isUnit_iff.2
    (IsLocalization.Away.algebraMap_isUnit (c.value q.point)))

variable {H : CommAlgCat.{0} k} [Algebra.Smooth k H]
  (hH : (S.group ⋙ forget GrpCat).CorepresentableBy H) (hN : (N : F) ≠ 0) [IsAlgClosure k F]

variable {D M} in
include hH hN in
/-- Every cocycle near a point where the coordinates vanish comes from the complement of the cone,
up to a coboundary on an étale neighbourhood. A cocycle from this complement is a coboundary, if it
is one near the point. -/
theorem IsRestriction.exists_app_eq {q : LisseEtale S F} {α : M.complement F →ₐ[k] D.ring q}
    (hα : D.IsRestriction M α) (hq : IsUnit (M.a _ q.point)) {Q : GeometricPoint S F}
    (g : Q.scheme ⟶ q) (hg : ∀ i, Q.value (g.algHom (M.z _ q.point i)) = 0) :
    (∀ s : X.X₂.obj.obj (op Q.scheme), X.g.hom.app _ s = 0 → ∃ w : J.obj n (M.complement F),
      N • w = 0 ∧ J.d n _ w = 0 ∧ ∀ t : X.X₂.obj.obj (op q), D.val q t = J.map n α w →
        ∃ (Q' : GeometricPoint S F) (b : Q' ⟶ Q) (y : _),
          X.f.hom.app _ y = X.X₂.obj.map b.1.op (s - X.X₂.obj.map g.op t)) ∧
    ∀ (w : J.obj n (M.complement F)) (t : X.X₂.obj.obj (op q)), N • w = 0 → J.d n _ w = 0 →
      D.val q t = J.map n α w → (∃ y, X.f.hom.app _ y = X.X₂.obj.map g.op t) →
        ∃ y, X.f.hom.app _ y = t := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have := isScalarTower_ring Q.scheme
  have : Algebra.FiniteType F Q.scheme.ring := Q.scheme.finiteType
  let R₁ := Q.scheme.ring
  let B := D.ring Q.scheme
  let x : S.Points R₁ := mapPoint g.algHom q.point
  have hx : g.translation • Q.scheme.point = x := g.translation_smul
  have hx' : IsSmooth x := hx ▸ Q.scheme.isSmooth.smul _
  have hax : IsUnit (M.a _ x) := M.isSmoothMap.map_a g.algHom q.point ▸ hq.map g.algHom
  have : IsLocalization.Away (c.value x) B :=
    .of_associated (r := c.value Q.scheme.point) (hx ▸ (c.associated_value_smul _ _).symm)
  let ε : R₁ →ₐ[F] F := { Q.value with commutes' := fun r ↦ congr($(Q.value_comp_structureMap) r) }
  have hz (i) : M.z _ x i = g.algHom (M.z _ q.point i) :=
    (M.isSmoothMap.map_z g.algHom q.point i).symm
  have hε (i) : ε (M.z _ x i) = 0 := hz i ▸ hg i
  let φ : M.complement F →ₐ[k] B := (D.map g).comp α
  have hφ (r : F) : φ (algebraMap F _ r) = algebraMap R₁ B (algebraMap F R₁ r) :=
    (congr_arg (D.map g) (hα.1 r)).trans ((D.map_algebraMap g _).trans
      (congr_arg (algebraMap R₁ B) congr($(g.comp_structureMap) r)))
  have hφ' (i) : φ (algebraMap (MvPolynomial M.ι F) _ (.X i)) = algebraMap R₁ B (M.z _ x i) :=
    (congr_arg (D.map g) (hα.2 i)).trans ((D.map_algebraMap g _).trans (congr_arg _ (hz i).symm))
  refine ⟨fun s hs ↦ ?_, fun w t hw hw' ht h ↦ ?_⟩
  · obtain ⟨w, hw, hw', E, _, _, e, _, he, h⟩ := M.exists_isTorsionBoundary_sub hH J hN hx' hax hε
      hφ hφ' ((D.smul_eq_zero_iff _).2 ⟨s, rfl⟩) ((D.isCocycle_iff _).1 hs)
    refine ⟨w, hw, hw', fun t ht ↦ ?_⟩
    let : Algebra k E := ((algebraMap R₁ E).comp (algebraMap k R₁)).toAlgebra
    have : IsScalarTower k R₁ E := .of_algebraMap_eq' rfl
    let e' : E →ₐ[k] F := { e with
      commutes' := fun r ↦ congr($he (algebraMap k R₁ r)).trans (Q.value.commutes r) }
    let Q' : GeometricPoint S F := ⟨Q.scheme.ofEtale E, e', AlgHom.ext fun r ↦
      congr($he (Q.scheme.structureMap r)).trans congr($(Q.value_comp_structureMap) r)⟩
    let i : Q' ⟶ Q := ⟨Q.scheme.ofEtaleMap E, Q.scheme.isEtale_ofEtaleMap E,
      AlgHom.ext fun r ↦ congr($he r)⟩
    refine ⟨Q', i, (D.isBoundary_iff _).2 ?_⟩
    let j : E →+* D.ring Q'.scheme := algebraMap Q'.scheme.ring (D.ring Q'.scheme)
    obtain ⟨θ, hθ, -⟩ := exists_algHom_tensorProduct (R := R₁) (D.map i.1) j
      (RingHom.ext fun r ↦ D.map_algebraMap i.1 r)
    have hθ' : θ.comp Algebra.TensorProduct.includeLeft = D.map i.1 := AlgHom.ext hθ
    have h₂ := h.map θ
    rw [← J.map_comp, hθ', J.map_comp] at h₂
    rwa [D.val_map, map_sub, D.val_map, ht]
  · rw [D.isBoundary_iff, D.val_map, ht, ← J.map_comp] at h
    rw [D.isBoundary_iff, ht]
    exact (M.isTorsionBoundary_of_map hH J hN hx' hax hε hφ hφ' hw hw' h).map α

include D hH hN

/-- The cohomology sheaf of the open parts, if near every point the function `c` is described by a
cone whose complement has finitely many torsion classes. -/
theorem hasStalkSections (h : ∀ (p : LisseEtale S F) (P : PrimeSpectrum p.ring), ∃ M : ConeModel c,
    M.IsApex p.point P ∧ ∃ s : Set (J.obj n (M.complement F)), s.Finite ∧
      ∀ w, N • w = 0 → J.d n _ w = 0 → ∃ w' ∈ s, J.IsTorsionBoundary N n (w - w')) :
    HasStalkSections X.homology := by
  refine hasStalkSections_homology X fun p P ↦ ?_
  obtain ⟨M, ⟨ha, hz⟩, s, hs, hs'⟩ := h p P
  let A := Localization.Away (M.a _ p.point)
  have : Algebra.Etale p.ring A := .of_isLocalizationAway (M.a _ p.point)
  let q : LisseEtale S F := p.ofEtale A
  let f : q ⟶ p := p.ofEtaleMap A
  have hq' : IsUnit (M.a _ q.point) := M.isSmoothMap.map_a f.algHom p.point ▸
    IsLocalization.Away.algebraMap_isUnit (S := A) (M.a _ p.point)
  obtain ⟨α, hα⟩ := D.exists_isRestriction hq'
  let W : Submodule R (X.X₂.obj.obj (op q)) :=
    { carrier := {s | ∃ w : J.obj n (M.complement F),
        N • w = 0 ∧ J.d n _ w = 0 ∧ D.val q s = J.map n α w}
      zero_mem' := ⟨0, smul_zero _, map_zero _, by simp⟩
      add_mem' := by
        rintro s t ⟨w, hw, hw', h⟩ ⟨w₁, hw₁, hw₁', h₁⟩
        exact ⟨w + w₁, by rw [smul_add, hw, hw₁, add_zero], by rw [map_add, hw', hw₁', add_zero],
          by rw [map_add, map_add, h, h₁]⟩
      smul_mem' := by
        rintro a s ⟨w, hw, hw', h⟩
        obtain ⟨m, hm⟩ := D.exists_val_smul q a s
        exact ⟨m • w, by rw [smul_comm, hw, smul_zero], by rw [map_nsmul, hw', smul_zero],
          by rw [hm, h, map_nsmul]⟩ }
  have hW {w : J.obj n (M.complement F)} (hw : N • w = 0) : ∃ t, D.val q t = J.map n α w :=
    (D.smul_eq_zero_iff q).1 (by rw [← map_nsmul, hw, map_zero])
  refine ⟨q, f, p.isEtale_ofEtaleMap A,
    (PrimeSpectrum.localization_away_comap_range A (M.a _ p.point)).ge ha, W, ?_, ?_,
      fun Q g hg ↦ ?_⟩
  · rintro t ⟨w, -, hw, ht⟩
    rw [D.isCocycle_iff, ht, J.d_map, hw, map_zero]
  · choose! σ hσ using fun (w : J.obj n (M.complement F)) (hw : N • w = 0) ↦ hW hw
    refine ⟨σ '' s, hs.image σ, ?_⟩
    rintro t ⟨w, hw, hw', ht⟩
    obtain ⟨w₁, hw₁, h₁⟩ := hs' w hw hw'
    refine ⟨_, ⟨w₁, hw₁, rfl⟩, (D.isBoundary_iff q).2 ?_⟩
    rw [map_sub, ht, hσ _ (by simpa [smul_sub, hw] using h₁.smul_eq_zero), ← map_sub]
    exact h₁.map α
  · obtain ⟨h₁, h₂⟩ := hα.exists_app_eq hH hN hq' g fun i ↦ by
      have h₁ : M.z _ q.point i = f.algHom (M.z _ p.point i) :=
        (M.isSmoothMap.map_z f.algHom p.point i).symm
      exact h₁ ▸ (PrimeSpectrum.le_iff_specializes _ _).2 hg (hz i)
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · obtain ⟨w, hw, hw', h₁⟩ := h₁ s hs
      obtain ⟨t, ht⟩ := hW hw
      exact ⟨t, ⟨w, hw, hw', ht⟩, h₁ t ht⟩
    · rintro t ⟨w, hw, hw', ht⟩ h
      exact h₂ w t hw hw' ht h

/-- The short complex of the open parts is exact, if near every point the function `c` is described
by a cone whose complement has no torsion classes. -/
theorem exact (h : ∀ (p : LisseEtale S F) (P : PrimeSpectrum p.ring), ∃ M : ConeModel c,
    M.IsApex p.point P ∧ ∀ w : J.obj n (M.complement F), N • w = 0 → J.d n _ w = 0 →
      J.IsTorsionBoundary N n w) : X.Exact := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  refine exact_of_locally _ fun p s hs ↦
    ⟨Presheaf.imageSieve X.f.hom s, fun P ↦ ?_, fun q f hf ↦ hf⟩
  obtain ⟨v, hv, hP⟩ := p.exists_value P
  let Q : GeometricPoint S F := ⟨p, v, hv⟩
  obtain ⟨M, ⟨ha, hz⟩, hM⟩ := h p Q.prime
  let A := Localization.Away (M.a _ p.point)
  have : Algebra.Etale p.ring A := .of_isLocalizationAway (M.a _ p.point)
  let q : LisseEtale S F := p.ofEtale A
  let f : q ⟶ p := p.ofEtaleMap A
  have hq : IsUnit (M.a _ q.point) := M.isSmoothMap.map_a f.algHom p.point ▸
    IsLocalization.Away.algebraMap_isUnit (S := A) (M.a _ p.point)
  obtain ⟨α, hα⟩ := D.exists_isRestriction hq
  obtain ⟨T, hT⟩ := (PrimeSpectrum.localization_away_comap_range A (M.a _ p.point)).ge ha
  obtain ⟨Q₁, a, g, h₁, -⟩ := Q.exists_lift (𝟙 _) (p.isEtale_ofEtaleMap A) T hT.symm
  have h₂ (x : p.ring) : Q₁.value (g.algHom (f.algHom x)) = v x :=
    (congr_arg (fun e : Q₁.scheme ⟶ p ↦ Q₁.value (e.algHom x)) h₁).symm.trans congr($(a.2.2) x)
  obtain ⟨w, hw, hw', h₃⟩ := (hα.exists_app_eq hH hN hq g fun i ↦
    (congr_arg (Q₁.value <| g.algHom ·) (M.isSmoothMap.map_z f.algHom p.point i).symm).trans
      ((h₂ _).trans (hz i))).1 (X.X₂.obj.map a.1.op s)
        (congr($(X.g.hom.naturality a.1.op) s).trans
          ((congr_arg (X.X₃.obj.map a.1.op) hs).trans (map_zero _)))
  obtain ⟨t, ht⟩ := (D.smul_eq_zero_iff q (x := J.map n α w)).1 (by rw [← map_nsmul, hw, map_zero])
  obtain ⟨y, rfl⟩ := (D.isBoundary_iff q).2 (ht ▸ (hM w hw hw').map α)
  obtain ⟨Q', b, y', hy'⟩ := h₃ _ ht
  refine ⟨Q'.scheme, (b ≫ a).1, ⟨y' + X.X₁.obj.map (b.1 ≫ g).op y, ?_⟩, (b ≫ a).2.1,
    ((PrimeSpectrum.le_iff_specializes P Q.prime).1 fun a ha ↦ hP a ha).mem_open
      (Weil.isOpenMap_spectrumMap (b ≫ a).2.1).isOpen_range ⟨Q'.prime, comap_prime (b ≫ a)⟩⟩
  have h₄ : X.f.hom.app _ (X.X₁.obj.map (b.1 ≫ g).op y) =
      X.X₂.obj.map b.1.op (X.X₂.obj.map g.op (X.f.hom.app _ y)) :=
    congr($(X.f.hom.naturality (b.1 ≫ g).op) y).trans congr($(X.X₂.obj.map_comp g.op b.1.op) _)
  rw [map_add, h₄, hy', map_sub, sub_add_cancel]
  exact congr($(X.X₂.obj.map_comp a.1.op b.1.op) s).symm

end OpenCochains

end Supplements.WebsterWilliamson

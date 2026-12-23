/-
Morphisms between theories of paths from those of regular paths.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.RegularTheory

/-!
# Morphisms of regular paths

Let morphisms between the objects of the regular paths of two pairs of families of circles, for one
datum of each pair, commute with the isomorphisms of regular paths.  Then they extend to all paths.
If they are constant near continuous paths over curves of marked surfaces, they commute with the
identifications of the paths over different surfaces.

## Main definitions

* `RefinedNotions.SignedNaturality.RegularMap`: morphisms of regular paths.
* `RefinedNotions.SignedNaturality.RegularMap.pathHom`: those of all paths.

## Main results

* `RefinedNotions.SignedNaturality.RegularMap.isCoherentMap`: they form a coherent map.
-/

open CategoryTheory Set Filter Topology HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality (PathDatum LowPath IsContinuousDatum IsContinuousCurve)
open scoped ContDiff ENNReal Manifold

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

section Sigma

variable {C : Type u} [Category.{v} C]

/-- A morphism with its two objects. -/
abbrev sigmaHom {A B : C} (φ : A ⟶ B) : Σ Z : C × C, Z.1 ⟶ Z.2 :=
  ⟨(A, B), φ⟩

/-- A morphism that corresponds to another one along two identities. -/
theorem sigmaHom_eq_of_comp_eq {A B Z A' B' Z' : C} {a : A ≅ B} {b : A' ≅ B'} {f : A ⟶ A'}
    {g : B ⟶ B'} (ha : sigmaIso a = sigmaIso (Iso.refl Z))
    (hb : sigmaIso b = sigmaIso (Iso.refl Z')) (h : f ≫ b.hom = a.hom ≫ g) (h₁ : Z = A)
    (h₂ : A' = Z') : sigmaHom g = sigmaHom (eqToHom h₁ ≫ f ≫ eqToHom h₂) := by
  subst h₁ h₂
  obtain ⟨ha₁, ha₂⟩ := Sigma.mk.inj ha
  obtain ⟨hb₁, hb₂⟩ := Sigma.mk.inj hb
  obtain rfl : B = Z := congrArg Prod.snd ha₁
  obtain rfl : B' = A' := congrArg Prod.snd hb₁
  rw [eq_of_heq ha₂, eq_of_heq hb₂, Iso.refl_hom, Iso.refl_hom, Category.id_comp,
    Category.comp_id] at h
  simp [h]

/-- Composites with equal isomorphisms on both sides. -/
theorem sigmaHom_comp_eq {A₀ A B B₀ A₀' A' B' B₀' : C} {a : A₀ ≅ A} {f : A ⟶ B} {b : B ≅ B₀}
    {a' : A₀' ≅ A'} {f' : A' ⟶ B'} {b' : B' ≅ B₀'} (ha : sigmaIso a = sigmaIso a')
    (hf : sigmaHom f = sigmaHom f') (hb : sigmaIso b = sigmaIso b') :
    sigmaHom (a.hom ≫ f ≫ b.hom) = sigmaHom (a'.hom ≫ f' ≫ b'.hom) := by
  obtain ⟨ha₁, ha₂⟩ := Sigma.mk.inj ha
  obtain ⟨hb₁, hb₂⟩ := Sigma.mk.inj hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb₁
  rw [eq_of_heq ha₂, eq_of_heq hb₂, eq_of_heq (Sigma.mk.inj hf).2]

end Sigma

variable {N : ℕ} {M : MultiDiagram N} {i j i' j' : Fin N} {hij : i ≠ j} {hij' : i' ≠ j'}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {S : Set (M.Generator i j)} {S' : Set (M.Generator i' j')} {C : Type u}
  [Category.{v} C]

/-- Morphisms between the objects of the regular paths of two pairs of families, for one datum of
each pair, that commute with the isomorphisms of regular paths. -/
structure RegularMap (F : RegularTheory (D := M.pair i j hij) S C)
    (G : RegularTheory (D := M.pair i' j' hij') S' C) where
  /-- The data of the first pair. -/
  fst : AnalyticData (M.pair i j hij)
  /-- The data of the second pair. -/
  snd : AnalyticData (M.pair i' j' hij')
  /-- The morphism of two regular paths. -/
  hom {X : MarkedSurface M.Surface} {P : SurfacePath (M.pair i j hij) X}
    {Q : SurfacePath (M.pair i' j' hij') X} (h : F.IsRegular fst P) (h' : G.IsRegular snd Q) :
    F.obj P ⟶ G.obj Q
  change_comp {X : MarkedSurface M.Surface} {P R : SurfacePath (M.pair i j hij) X}
    {Q : SurfacePath (M.pair i' j' hij') X} (h : F.IsRegular fst P) (g : F.IsRegular fst R)
    (h' : G.IsRegular snd Q) : (F.change h g).hom ≫ hom g h' = hom h h'
  comp_change {X : MarkedSurface M.Surface} {P : SurfacePath (M.pair i j hij) X}
    {Q R : SurfacePath (M.pair i' j' hij') X} (h : F.IsRegular fst P) (h' : G.IsRegular snd Q)
    (g' : G.IsRegular snd R) : hom h h' ≫ (G.change h' g').hom = hom h g'

namespace RegularMap

variable {F : RegularTheory (D := M.pair i j hij) S C}
  {G : RegularTheory (D := M.pair i' j' hij') S' C} (φ : RegularMap F G)
  {X : MarkedSurface M.Surface}

section Data

variable {A B : AnalyticData (M.pair i j hij)} {A' B' : AnalyticData (M.pair i' j' hij')}
  {P R : SurfacePath (M.pair i j hij) X} {Q R' : SurfacePath (M.pair i' j' hij') X}
  (h : F.IsRegular A P) (g : F.IsRegular B R) (h' : G.IsRegular A' Q) (g' : G.IsRegular B' R')

/-- The morphism of two regular paths of any data. -/
def dataHom : F.obj P ⟶ G.obj Q :=
  (F.iso h (F.exists_common X φ.fst φ.fst φ.fst).choose_spec.1).hom ≫
    φ.hom (F.exists_common X φ.fst φ.fst φ.fst).choose_spec.1
      (G.exists_common X φ.snd φ.snd φ.snd).choose_spec.1 ≫
        (G.iso (G.exists_common X φ.snd φ.snd φ.snd).choose_spec.1 h').hom

/-- It commutes with the isomorphisms of the first path. -/
theorem iso_comp_dataHom : (F.iso h g).hom ≫ φ.dataHom g h' = φ.dataHom h h' := by
  rw [dataHom, ← Category.assoc, ← Iso.trans_hom, F.iso_trans]
  rfl

/-- It commutes with the isomorphisms of the second path. -/
theorem dataHom_comp_iso : φ.dataHom h h' ≫ (G.iso h' g').hom = φ.dataHom h g' := by
  rw [dataHom, Category.assoc, Category.assoc, ← Iso.trans_hom, G.iso_trans]
  rfl

/-- The morphism of regular paths of the data. -/
theorem dataHom_eq_hom (h : F.IsRegular φ.fst P) (h' : G.IsRegular φ.snd Q) :
    φ.dataHom h h' = φ.hom h h' := by
  rw [dataHom, F.iso_eq_change, G.iso_eq_change, φ.comp_change, φ.change_comp]

end Data

variable (r r' : PathDatum (D := M.pair i j hij) S X)
  (q q' : PathDatum (D := M.pair i' j' hij') S' X)

/-- The morphism of two paths: that of regular paths near them. -/
def pathHom : F.obj r.2.1 ⟶ G.obj q.2.1 :=
  eqToHom (F.exists_near r).choose_spec.choose_spec.1.symm ≫
    φ.dataHom (F.exists_near r).choose_spec.choose (G.exists_near q).choose_spec.choose ≫
      eqToHom (G.exists_near q).choose_spec.choose_spec.1

/-- It commutes with the isomorphisms of the first path. -/
theorem pathIso_comp_pathHom : (F.pathIso r r').hom ≫ φ.pathHom r' q = φ.pathHom r q := by
  simp only [RegularTheory.pathIso, pathHom, Iso.trans_hom, eqToIso.hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (F.iso _ _).hom, φ.iso_comp_dataHom]

/-- It commutes with the isomorphisms of the second path. -/
theorem pathHom_comp_pathIso : φ.pathHom r q ≫ (G.pathIso q q').hom = φ.pathHom r q' := by
  simp only [RegularTheory.pathIso, pathHom, Iso.trans_hom, eqToIso.hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (φ.dataHom _ _), φ.dataHom_comp_iso]

/-- It commutes with the isomorphisms of both paths. -/
theorem pathIso_comp_pathHom_comp : (F.pathIso r r').hom ≫ φ.pathHom r' q ≫ (G.pathIso q q').hom =
    φ.pathHom r q' := by
  rw [φ.pathHom_comp_pathIso, φ.pathIso_comp_pathHom]

/-- **The morphism of two paths** is that of all regular paths near them. -/
theorem eventually_dataHom_eq_pathHom :
    ∀ᶠ p in 𝓝 r.2.1 ×ˢ 𝓝 q.2.1, ∀ (h : F.IsRegular r.1 p.1) (h' : G.IsRegular q.1 p.2),
      sigmaHom (φ.dataHom h h') = sigmaHom (φ.pathHom r q) := by
  have e := (F.exists_near r).choose_spec.choose_spec
  have e' := (G.exists_near q).choose_spec.choose_spec
  filter_upwards [prod_mem_prod e.2 e'.2] with p hp h h'
  exact sigmaHom_eq_of_comp_eq (hp.1 h) (hp.2 h') ((φ.dataHom_comp_iso _ _ _).trans
    (φ.iso_comp_dataHom _ _ _).symm) e.1.symm e'.1

/-- **The morphism of two regular paths.** -/
theorem pathHom_eq_dataHom (h : F.IsRegular r.1 r.2.1) (h' : G.IsRegular q.1 q.2.1) :
    φ.pathHom r q = φ.dataHom h h' := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 (φ.eventually_dataHom_eq_pathHom r q)
  exact (eq_of_heq (Sigma.mk.inj
    (hUV (mk_mem_prod (mem_of_mem_nhds hU) (mem_of_mem_nhds hV)) h h')).2).symm

/-- The morphisms of regular paths are constant near continuous paths. -/
def IsContinuous : Prop :=
  ∀ {c : ℝ → MarkedSurface M.Surface}, (IsSurfaceFamily univ fun t => (c t).map) →
    ∀ (r : ∀ t, LowPath φ.fst 3 S (c t)) (q : ∀ t, LowPath φ.snd 3 S' (c t)),
      (IsContinuousCurve φ.fst.nearDiagonal c fun t => (r t).1) →
      (IsContinuousCurve φ.snd.nearDiagonal c fun t => (q t).1) →
      ∃ e : F.obj (r 0).1 ⟶ G.obj (q 0).1, ∀ᶠ t in 𝓝 0, ∀ᶠ p in 𝓝 (r t).1 ×ˢ 𝓝 (q t).1,
        ∀ (h : F.IsRegular φ.fst p.1) (h' : G.IsRegular φ.snd p.2),
          sigmaHom (φ.hom h h') = sigmaHom e

variable {φ}

/-- **The morphisms of all paths** are a coherent map. -/
theorem isCoherentMap (hF : F.IsContinuous) (hG : G.IsContinuous) (hφ : φ.IsContinuous) :
    hF.pathTheory.family.IsCoherentMap hG.pathTheory.family fun _ r q => φ.pathHom r q where
  iso_comp _ r r' q := φ.pathIso_comp_pathHom r r' q
  comp_iso _ r q q' := φ.pathHom_comp_pathIso r q q'
  eventually_eq {c r q} hr hq := by
    have hc : IsSurfaceFamily univ fun t => (c t).map := by
      obtain ⟨A, p, -, hp⟩ := hr
      exact hp.isSurfaceFamily
    obtain ⟨s, -, hs, -⟩ := hF.exists_common φ.fst φ.fst hc
    obtain ⟨s', -, hs', -⟩ := hG.exists_common φ.snd φ.snd hc
    obtain ⟨g, hg⟩ := hφ hc s s' hs hs'
    have key : ∀ᶠ t in 𝓝 0, sigmaHom (φ.pathHom ⟨φ.fst, s t⟩ ⟨φ.snd, s' t⟩) = sigmaHom g := by
      filter_upwards [hg] with t ht
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 ht
      obtain ⟨U', hU', V', hV', hUV'⟩ := mem_prod_iff.1
        (φ.eventually_dataHom_eq_pathHom (X := c t) ⟨φ.fst, s t⟩ ⟨φ.snd, s' t⟩)
      obtain ⟨P, hP, hA⟩ := F.exists_isRegular (s t) (inter_mem hU hU')
      obtain ⟨Q, hQ, hA'⟩ := G.exists_isRegular (s' t) (inter_mem hV hV')
      rw [← hUV' (mk_mem_prod hP.2 hQ.2) hA hA', φ.dataHom_eq_hom]
      exact hUV (mk_mem_prod hP.1 hQ.1) hA hA'
    filter_upwards [key, hF.pathTheory.eventually_pathIso_eq hr ⟨φ.fst, s, rfl, hs⟩,
      hG.pathTheory.eventually_pathIso_eq ⟨φ.snd, s', rfl, hs'⟩ hq] with t h₁ h₂ h₃
    have e := fun t => φ.pathIso_comp_pathHom_comp (X := c t) (r t) ⟨φ.fst, s t⟩ ⟨φ.snd, s' t⟩ (q t)
    exact (congrArg sigmaHom (e t)).symm.trans ((sigmaHom_comp_eq h₂
      (h₁.trans key.self_of_nhds.symm) h₃).trans (congrArg sigmaHom (e 0)))

end RegularMap

end RefinedNotions.SignedNaturality

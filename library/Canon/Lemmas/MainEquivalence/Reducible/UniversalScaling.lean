import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.AffinePoints
import Canon.Lemmas.MainEquivalence.Push.Cocycle
import Canon.MainEquivalence.UniversalSection

/-!
# The scaling of a universal section

The sections of a line are the points of a vector bundle, and over it stands a universal section
`s`. The universal property gives a scaling `h : A → A[X]` of the algebra `A` of this bundle, for
which the inverse image of `s` is the product `X s`. At invertible values of `X` the line with the
section `X s` is isomorphic to the line with the section `s`.

## Main definitions and results

* `MainEquivalence.torsorTranslation`: translations of torsors for commutative groups.
* `MainEquivalence.SectionOfLine.exists_iso_of_smul`: products with invertible functions.
* `MainEquivalence.IsUniversalSection.exists_scaling`: the scaling.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands WithConv
open scoped MonObj Polynomial LaurentPolynomial

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

section Functions

variable {A B : CommAlgCat.{u} k}

theorem map_comp_lineFunction (f : A ⟶ B) (a : A) :
    (algSpec (.of k)).map f.op ≫ lineFunction a = lineFunction (f a) := by
  refine (algHomEquivSpec_comp f.hom _).symm.trans (congrArg algHomEquivSpec ?_)
  ext
  simp

theorem lineFunction_mul (a b : A) : lineFunction (a * b) = lineFunction a * lineFunction b := by
  refine Eq.trans (congrArg algHomEquivSpec ?_)
    (map_mul (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k ℕ) (T := A)) (toConv _) (toConv _))
  ext
  simp [AlgHom.convMul_apply, mul_pow]

theorem lineFunction_one : lineFunction (1 : A) = 1 := by
  refine Eq.trans (congrArg algHomEquivSpec ?_)
    (map_one (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k ℕ) (T := A)))
  ext
  simp [AlgHom.convOne_apply]

/-- Maps from an affine scheme to the affine line are functions. -/
theorem lineFunction_surjective : Function.Surjective (lineFunction (k := k) (A := A)) := by
  intro f
  obtain ⟨φ, rfl⟩ := algHomEquivSpec.surjective f
  refine ⟨φ (.single 1 1), congrArg algHomEquivSpec ?_⟩
  ext
  simp [← map_pow, AddMonoidAlgebra.single_pow]

theorem lineFunction_zero_mul {T : Over (Spec (CommRingCat.of k))}
    (p : T ⟶ X ⊗ (algSpec (.of k)).obj (op A)) (f : T ⟶ lineMonoid k) :
    (p ≫ snd _ _ ≫ lineFunction 0) * f = p ≫ snd _ _ ≫ lineFunction 0 := by
  refine hom_ext_affinePoints fun R _ _ w => ?_
  let w' : (algSpec (.of k)).obj (op (.of k R)) ⟶ T := w
  obtain ⟨g, hg⟩ := algHomEquivSpec.surjective (w ≫ p ≫ snd _ _)
  obtain ⟨b, hb⟩ := lineFunction_surjective (w' ≫ f)
  have h : w' ≫ p ≫ snd _ _ ≫ lineFunction 0 = lineFunction 0 := by
    refine Eq.trans ?_ ((map_comp_lineFunction (B := .of k R) (CommAlgCat.ofHom g) 0).trans
      (congrArg _ (map_zero g)))
    exact (congrArg (w' ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hg.symm))
  change w' ≫ _ = w' ≫ _
  rw [MonObj.comp_mul, h, ← hb, ← lineFunction_mul, zero_mul]

/-- Invertible functions are maps to the multiplicative group. -/
theorem exists_comp_lineUnitsInclusion (u : Aˣ) :
    ∃ τ : (algSpec (.of k)).obj (op A) ⟶ lineUnits k,
      τ ≫ lineUnitsInclusion k = lineFunction (u : A) := by
  refine ⟨algHomEquivSpec (AddMonoidAlgebra.lift k A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ u))),
    (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec ?_)⟩
  refine AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)
  rw [AlgHom.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single]
  simp

end Functions

/-- **Torsors for commutative groups have translations** by maps from the base to the group. -/
def torsorTranslation {G Y : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsCommMonObj G]
    (P : SchemeTorsor G Y) (τ : Y ⟶ G) : P ⟶ P where
  hom := lift (𝟙 _) (P.proj ≫ τ) ≫ P.act
  hom_proj := by rw [Category.assoc, P.act_proj, lift_fst_assoc, Category.id_comp]
  act_hom := by
    have h₁ := P.action.act_mul (fst P.tot G) (snd P.tot G) (fst P.tot G ≫ P.proj ≫ τ)
    have h₂ := P.action.act_mul (fst P.tot G) (fst P.tot G ≫ P.proj ≫ τ) (snd P.tot G)
    rw [mul_comm, h₂] at h₁
    rw [comp_lift_assoc, comp_lift_assoc, Category.comp_id, reassoc_of% P.act_proj,
      Category.comp_id, h₁]
    simp

/-- Maps of bundles factor over maps of algebras. -/
theorem exists_comp_eq_of_map {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {v w u : BunPoint X G} (c : v ⟶ w) (n : v ⟶ u) (g : w.algebra ⟶ u.algebra)
    (h : c.map ≫ g = n.map) : ∃ e : w ⟶ u, e.map = g ∧ c ≫ e = n :=
  have hw : X ◁ (algSpec (.of k)).map g.op ≫ X ◁ (algSpec (.of k)).map c.map.op =
      X ◁ (algSpec (.of k)).map n.map.op := by simp [← h]
  ⟨⟨g, c.torsor.lift n.torsor _ hw⟩, rfl,
    BunPoint.Hom.ext h (SchemeTorsor.MapOver.lift_hom_fst c.torsor n.torsor _ hw)⟩

variable {v w ℓ : BunPoint X (lineUnits k)}

namespace SectionOfLine

variable (s : SectionOfLine v.torsor)

/-- The inverse image of a section along a map of bundles. -/
def baseChange (m : v ⟶ w) : SectionOfLine w.torsor where
  toFun := m.torsor.hom ≫ s.toFun
  act_mul := by
    rw [reassoc_of% m.torsor.act_hom]
    exact (s.lift_act_mul _ _).trans (Category.assoc _ _ _)

/-- Inverse images of products of sections with functions. -/
theorem comp_smul (m : v ⟶ w) (a : v.algebra) :
    m.torsor.hom ≫ (s.smul a).toFun =
      (w.torsor.proj ≫ snd _ _ ≫ lineFunction (m.map a)) * (m.torsor.hom ≫ s.toFun) := by
  rw [smul, MonObj.comp_mul, reassoc_of% m.torsor.isPullback.w, whiskerLeft_snd_assoc,
    map_comp_lineFunction]

/-- Maps of bundles are inverse images. -/
theorem exists_iso_pullback (m : v ⟶ w) :
    ∃ i : w.torsor ≅ v.torsor.pullback (X ◁ (algSpec (.of k)).map m.map.op),
      i.hom.hom ≫ (s.pullback _).toFun = m.torsor.hom ≫ s.toFun := by
  let c := SchemeTorsor.MapOver.ofPullback v.torsor (X ◁ (algSpec (.of k)).map m.map.op)
  have h : (c.lift m.torsor (𝟙 _) (Category.id_comp _)).hom ≫ c.hom = m.torsor.hom :=
    SchemeTorsor.MapOver.lift_hom_fst c m.torsor (𝟙 _) (Category.id_comp _)
  exact ⟨(c.lift m.torsor (𝟙 _) (Category.id_comp _)).toIso rfl,
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.toFun) h)⟩

/-- **Inverse images of a section that differ by an invertible function** are isomorphic. -/
theorem exists_iso_of_smul {m n : v ⟶ w} {t : SectionOfLine w.torsor}
    (hm : m.torsor.hom ≫ s.toFun = t.toFun) (u : w.algebraˣ)
    (hn : n.torsor.hom ≫ s.toFun = (t.smul (u : w.algebra)).toFun) :
    ∃ θ : v.torsor.pullback (X ◁ (algSpec (.of k)).map n.map.op) ≅
        v.torsor.pullback (X ◁ (algSpec (.of k)).map m.map.op),
      θ.hom.hom ≫ (s.pullback _).toFun = (s.pullback _).toFun := by
  obtain ⟨τ, hτ⟩ := exists_comp_lineUnitsInclusion u
  obtain ⟨i, hi⟩ := s.exists_iso_pullback m
  obtain ⟨j, hj⟩ := s.exists_iso_pullback n
  let e := torsorTranslation w.torsor (snd _ _ ≫ τ)
  have he : e.hom ≫ (t.smul (u : w.algebra)).toFun = t.toFun := by
    rw [smul, MonObj.comp_mul, reassoc_of% e.hom_proj, ← hτ, mul_comm]
    have h := t.lift_act_mul (𝟙 _) (w.torsor.proj ≫ snd _ _ ≫ τ)
    rwa [Category.id_comp, Category.assoc, Category.assoc, ← Category.assoc (lift _ _)] at h
  have h₁ : (inv e).hom ≫ t.toFun = (t.smul (u : w.algebra)).toFun := by
    rw [← he, ← Category.assoc, ← SchemeTorsor.comp_hom, IsIso.inv_hom_id, SchemeTorsor.id_hom,
      Category.id_comp]
  have h₂ : j.inv.hom ≫ j.hom.hom = 𝟙 _ := congrArg SchemeTorsor.Hom.hom j.inv_hom_id
  refine ⟨j.symm ≪≫ (asIso e).symm ≪≫ i, ?_⟩
  change (j.inv.hom ≫ (inv e).hom ≫ i.hom.hom) ≫ _ = _
  rw [Category.assoc, Category.assoc, hi, hm, h₁, ← hn, ← hj, reassoc_of% h₂]

end SectionOfLine

namespace IsUniversalSection

variable {m : ℓ ⟶ v} {s : SectionOfLine v.torsor} (hm : IsUniversalSection m s)

include hm

/-- Maps are determined by the inverse image of a universal section. -/
theorem hom_ext {f g : v ⟶ w} (h : m ≫ f = m ≫ g)
    (h' : f.torsor.hom ≫ s.toFun = g.torsor.hom ≫ s.toFun) : f = g :=
  (hm (m ≫ g) (s.baseChange g)).unique ⟨h, h'⟩ ⟨rfl, rfl⟩

/-- **The scaling of a universal section.** -/
theorem exists_scaling {z : v ⟶ ℓ} (hmz : m ≫ z = 𝟙 ℓ) {s₀ : SectionOfLine ℓ.torsor}
    (hz : z.torsor.hom ≫ s.toFun = (s₀.smul 0).toFun) :
    ∃ h : v.algebra →ₐ[k] v.algebra[X], (∀ a, (h a).eval 1 = a) ∧
      (∀ a, (h a).eval 0 = m.map (z.map a)) ∧ (∀ r, h (m.map r) = .C (m.map r)) ∧
      (∀ a, (h a).map z.map.hom.toRingHom = .C (z.map a)) ∧
      ∃ f g : v.algebra ⟶ .of k v.algebra[T;T⁻¹],
        f.hom = (Polynomial.toLaurentAlg.restrictScalars k).comp h ∧
        g.hom = IsScalarTower.toAlgHom k _ _ ∧
        ∃ θ : v.torsor.pullback (X ◁ (algSpec (.of k)).map f.op) ≅
            v.torsor.pullback (X ◁ (algSpec (.of k)).map g.op),
          θ.hom.hom ≫ (s.pullback _).toFun = (s.pullback _).toFun := by
  let extend {u : BunPoint X (lineUnits k)} {B : Type u} [CommRing B] [Algebra k B]
      (f : u.algebra →ₐ[k] B) :
      u ⟶ ⟨.of k B, u.torsor.pullback (X ◁ (algSpec (.of k)).map (CommAlgCat.ofHom f).op)⟩ :=
    ⟨CommAlgCat.ofHom f, .ofPullback _ _⟩
  let c := extend (IsScalarTower.toAlgHom k v.algebra v.algebra[X])
  obtain ⟨g, ⟨hg, hgs⟩, -⟩ := hm (m ≫ c) ((s.baseChange c).smul (Polynomial.X : v.algebra[X]))
  have key {u : BunPoint X (lineUnits k)} (e : _ ⟶ u) : (g ≫ e).torsor.hom ≫ s.toFun =
      (u.torsor.proj ≫ snd _ _ ≫ lineFunction (e.map (Polynomial.X : v.algebra[X]))) *
        ((c ≫ e).torsor.hom ≫ s.toFun) :=
    (Category.assoc _ _ _).trans ((congrArg (e.torsor.hom ≫ ·) hgs).trans
      (((s.baseChange c).comp_smul e _).trans (congrArg (_ * ·) (Category.assoc _ _ _).symm)))
  have zero {u : BunPoint X (lineUnits k)} (e : ℓ ⟶ u) : (z ≫ e).torsor.hom ≫ s.toFun =
      u.torsor.proj ≫ snd _ _ ≫ lineFunction 0 := by
    refine (Category.assoc _ _ _).trans ((congrArg (e.torsor.hom ≫ ·) hz).trans
      ((s₀.comp_smul e _).trans ?_))
    rw [map_zero, lineFunction_zero_mul]
  have eval (a : v.algebra) :
      ∃ e, (∀ p : v.algebra[X], e.map p = p.eval a) ∧ c ≫ e = 𝟙 v := by
    obtain ⟨e, he, h⟩ := exists_comp_eq_of_map c (𝟙 v)
      (CommAlgCat.ofHom ((Polynomial.aeval a).restrictScalars k))
      (CommAlgCat.hom_ext (AlgHom.ext fun b => Polynomial.aeval_C a b))
    exact ⟨e, fun p => (congrArg (· p) he).trans (Polynomial.coe_aeval_eq_eval a ▸ rfl), h⟩
  refine ⟨g.map.hom, fun a => ?_, fun a => ?_, fun r => ?_, fun a => ?_, ?_⟩
  · obtain ⟨e, he, h⟩ := eval 1
    have h' : g ≫ e = 𝟙 v := hm.hom_ext (by rw [reassoc_of% hg, h]) (by
      rw [key, h, he, Polynomial.eval_X, lineFunction_one, MonObj.comp_one, MonObj.comp_one,
        one_mul])
    exact (he _).symm.trans (congrArg (fun f : v ⟶ v => f.map a) h')
  · obtain ⟨e, he, h⟩ := eval 0
    have h' : g ≫ e = z ≫ m := hm.hom_ext
      (by rw [reassoc_of% hg, h, reassoc_of% hmz, Category.comp_id])
      (by rw [key, he, Polynomial.eval_X, lineFunction_zero_mul, zero])
    exact (he _).symm.trans (congrArg (fun f : v ⟶ v => f.map a) h')
  · exact congrArg (fun f : ℓ ⟶ _ => f.map r) hg
  · let c' := extend (IsScalarTower.toAlgHom k ℓ.algebra ℓ.algebra[X])
    obtain ⟨e, he, h⟩ := exists_comp_eq_of_map c (z ≫ c')
      (CommAlgCat.ofHom (Polynomial.mapAlgHom z.map.hom))
      (CommAlgCat.hom_ext (AlgHom.ext fun b => Polynomial.map_C _))
    have h' : g ≫ e = z ≫ c' := hm.hom_ext (by rw [reassoc_of% hg, h])
      (by rw [key, h, zero, mul_comm, lineFunction_zero_mul])
    exact (congrArg (· (g.map a)) he).symm.trans (congrArg (fun f : v ⟶ _ => f.map a) h')
  · let c' := extend (IsScalarTower.toAlgHom k v.algebra v.algebra[T;T⁻¹])
    obtain ⟨e, he, h⟩ := exists_comp_eq_of_map c c'
      (CommAlgCat.ofHom (Polynomial.toLaurentAlg.restrictScalars k))
      (CommAlgCat.hom_ext (AlgHom.ext fun b => Polynomial.toLaurent_C b))
    refine ⟨(g ≫ e).map, c'.map,
      congrArg (fun f : CommAlgCat.of k v.algebra[X] ⟶ _ => f.hom.comp g.map.hom) he, rfl,
      s.exists_iso_of_smul (t := s.baseChange c') rfl (LaurentPolynomial.isUnit_T 1).unit ?_⟩
    rw [key, h, he]
    exact congrArg (fun b => (_ ≫ _ ≫ lineFunction b) * _) Polynomial.toLaurent_X

end IsUniversalSection

end MainEquivalence

end

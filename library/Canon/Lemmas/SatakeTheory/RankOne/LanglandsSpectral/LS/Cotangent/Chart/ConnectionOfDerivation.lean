import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.FirstOrder.ChartDerivation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.FamilyTransport

/-!
# Connections from derivations on an affine curve with a coordinate

Let the affine curve `Spec A` have an étale coordinate with vector field `D` and let `P` be a
torsor on its product with `Spec R`, given by an affine torsor over `R ⊗ A`. Two first order close
points with the same parameter differ by `e (u ∘ D)`, `e` the difference of the coordinates, so an
equivariant derivation over `D` carries points of the torsor between them and is the derivation of
a connection.

## Main results

* `LanglandsSpectral.exists_hasDerivation`: the connection of a derivation.
* `LanglandsSpectral.commutes_of_isRestriction`: maps that intertwine the derivations commute with
  the connections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry WithConv
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)
open AlgebraicGeometry.SchemeTorsor (pointAlong ConnectionAlongFst)
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open HopfAlgebra (AffineTorsor)
open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open scoped TensorProduct

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

/-- **A unique moving of points between two maps, natural and equivariant, identifies the inverse
images along them.** -/
theorem exists_pullbackIso_of_moved {k : Type u} [CommRing k]
    {Y N : Over (Spec (CommRingCat.of k))} {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {P : SchemeTorsor G Y} {q₂ q₁ : N ⟶ Y} {d : Y ⟶ N} (h₂ : d ≫ q₂ = 𝟙 Y) (h₁ : d ≫ q₁ = 𝟙 Y)
    (rel : ∀ (T : Type u) [CommRing T] [Algebra k T],
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) →
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) → Prop)
    (hex : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ N)
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot), p ≫ P.proj = c ≫ q₂ →
      ∃! x, x ≫ P.proj = c ≫ q₁ ∧ rel T p x)
    (hcomp : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] {p x},
      rel T p x → ∀ φ : T →ₐ[k] T', rel T' (algHomEquivSpec φ ≫ p) (algHomEquivSpec φ ≫ x))
    (hact : ∀ {T : Type u} [CommRing T] [Algebra k T] {p x}, rel T p x →
      ∀ g, rel T (lift p g ≫ P.act) (lift x g ≫ P.act))
    (hdiag : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot), rel T p p) :
    ∃ e : P.pullback q₂ ≅ P.pullback q₁, P.IsIdOnSection d q₂ q₁ h₂ h₁ e ∧
      ∀ (T : Type u) [CommRing T] [Algebra k T] (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ N)
        (p x) (hp : p ≫ P.proj = c ≫ q₂), x ≫ P.proj = c ≫ q₁ → rel T p x →
        pointAlong e c p hp = x := by
  have hp : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (P.pullback q₂).tot),
      (q ≫ P.pullbackFst q₂) ≫ P.proj = (q ≫ (P.pullback q₂).proj) ≫ q₂ := fun q => by
    rw [Category.assoc, SchemeTorsor.pullbackFst_proj, Category.assoc]
  choose M hM huniq using fun (T : Type u) [CommRing T] [Algebra k T]
    (q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (P.pullback q₂).tot) => hex T _ _ (hp q)
  obtain ⟨m, hm⟩ := exists_hom_affinePoints (W := (P.pullback q₂).tot) (Z := P.tot)
    (fun T _ _ q => M T q) fun φ q => huniq _ _ _
      ⟨by rw [Category.assoc, (hM _ q).1]; simp only [Category.assoc],
      by simpa only [Category.assoc] using hcomp (hM _ q).2 φ⟩
  have hproj : m ≫ P.proj = (P.pullback q₂).proj ≫ q₁ :=
    hom_ext_affinePoints fun T _ _ q => by rw [← Category.assoc, hm, (hM T q).1, Category.assoc]
  have hact' : (P.pullback q₂).act ≫ m = lift (fst _ _ ≫ m) (snd _ _) ≫ P.act := by
    refine hom_ext_affinePoints fun T _ _ q => ?_
    rw [← Category.assoc q (P.pullback q₂).act, hm, comp_lift_assoc, ← Category.assoc q (fst _ _),
      hm]
    refine (huniq _ _ _ ⟨?_, ?_⟩).symm
    · rw [Category.assoc, P.act_proj, lift_fst_assoc, (hM T _).1]
      exact congrArg (· ≫ q₁) ((Category.assoc _ _ _).trans
        ((congrArg (q ≫ ·) (P.pullback q₂).act_proj.symm).trans (Category.assoc _ _ _).symm))
    · have := hact (hM T (q ≫ fst _ G)).2 (q ≫ snd _ G)
      have e : (q ≫ (P.pullback q₂).act) ≫ P.pullbackFst q₂ =
          lift ((q ≫ fst _ G) ≫ P.pullbackFst q₂) (q ≫ snd _ G) ≫ P.act := by
        rw [Category.assoc, SchemeTorsor.act_pullbackFst, comp_lift_assoc, Category.assoc]
      rw [e]
      exact this
  let φ : P.pullback q₂ ⟶ P.pullback q₁ :=
    { hom := (P.isPullback_pullbackFst q₁).lift m (P.pullback q₂).proj hproj
      hom_proj := IsPullback.lift_snd _ _ _ _
      act_hom := by
        apply (P.isPullback_pullbackFst q₁).hom_ext
        · rw [Category.assoc, IsPullback.lift_fst, hact', Category.assoc,
            SchemeTorsor.act_pullbackFst, comp_lift_assoc]
          simp
        · rw [Category.assoc, IsPullback.lift_snd, Category.assoc, (P.pullback q₁).act_proj]
          simp [(P.pullback q₂).act_proj] }
  have hφ : φ.hom ≫ P.pullbackFst q₁ = m := IsPullback.lift_fst _ _ _ _
  refine ⟨asIso φ, ?_, fun T _ _ c p x hc hx h => ?_⟩
  · change P.sectionLift _ q₂ _ ≫ φ.hom = _
    apply (P.isPullback_pullbackFst q₁).hom_ext
    · refine hom_ext_affinePoints fun T _ _ q => ?_
      rw [SchemeTorsor.sectionLift_fst, Category.comp_id, Category.assoc, hφ, ← Category.assoc q,
        hm]
      refine (huniq _ _ _ ⟨?_, ?_⟩).symm
      · rw [Category.assoc q, SchemeTorsor.sectionLift_proj, Category.assoc, Category.assoc, h₁,
          Category.comp_id]
      · rw [Category.assoc, SchemeTorsor.sectionLift_fst, Category.comp_id]
        exact hdiag T q
    · rw [Category.assoc, φ.hom_proj, SchemeTorsor.sectionLift_proj,
        SchemeTorsor.sectionLift_proj]
  · change (P.isPullback_pullbackFst q₂).lift _ c hc ≫ φ.hom ≫ P.pullbackFst q₁ = _
    rw [hφ, hm]
    exact (huniq T _ _ ⟨by rw [IsPullback.lift_snd]; exact hx,
      by rw [IsPullback.lift_fst]; exact h⟩).symm

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}
  {A : Type u} [CommRing A] [Algebra k A] {R : Type u} [CommRing R] [Algebra k R]
  {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- Points of the product of an affine curve and the parameters are maps out of `R ⊗ A`. -/
theorem exists_algHom_prodChart [IsIso j] {T : Type u} [CommRing T] [Algebra k T]
    (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ (Spec (.of R)).asOver (Spec (.of k))) :
    ∃ u : R ⊗[k] A →ₐ[k] T, algHomEquivSpec u ≫ prodChart j R = w := by
  have : IsIso (prodChart j R) := (isPullback_prodChart j R).isIso_fst_of_isIso
  obtain ⟨u, hu⟩ := algHomEquivSpec.surjective (w ≫ inv (prodChart j R))
  exact ⟨u, by rw [hu, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

/-- Maps out of `R ⊗ A` are determined by their points. -/
theorem algHom_ext_prodChart [IsIso j] {T : Type u} [CommRing T] [Algebra k T]
    {u v : R ⊗[k] A →ₐ[k] T}
    (h : algHomEquivSpec u ≫ prodChart j R = algHomEquivSpec v ≫ prodChart j R) : u = v := by
  have : IsIso (prodChart j R) := (isPullback_prodChart j R).isIso_fst_of_isIso
  exact algHomEquivSpec.injective ((cancel_mono (prodChart j R)).1 h)

variable [Algebra (Polynomial k) A] [IsScalarTower k (Polynomial k) A]
  [Algebra.FormallyEtale (Polynomial k) A] {D : Derivation k A A}

/-- The coordinate, with parameters. -/
abbrev coordinate (R A : Type u) [CommRing R] [Algebra k R] [CommRing A]
    [Algebra (Polynomial k) A] [Algebra k A] : R ⊗[k] A :=
  (1 : R) ⊗ₜ algebraMap (Polynomial k) A Polynomial.X

/-- **First order close points with one parameter differ along the vector field.** -/
theorem eq_add_coordinate_mul [IsSeparated X.hom] [Mono j.left]
    (hD : D (algebraMap (Polynomial k) A Polynomial.X) = 1)
    {T : Type u} [CommRing T] [Algebra k T] {u v : R ⊗[k] A →ₐ[k] T}
    {c : (Spec (.of T)).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    (hu : c ≫ firstSnd X ▷ _ = algHomEquivSpec u ≫ prodChart j R)
    (hv : c ≫ firstFst X ▷ _ = algHomEquivSpec v ≫ prodChart j R) :
    (v (coordinate R A) - u (coordinate R A)) * (v (coordinate R A) - u (coordinate R A)) = 0 ∧
      ∀ b, v b = u b + (v (coordinate R A) - u (coordinate R A)) * u (baseDerivation R D b) := by
  let ι : A →ₐ[k] R ⊗[k] A := Algebra.TensorProduct.includeRight
  have hfst : ∀ {w : R ⊗[k] A →ₐ[k] T} {q : firstOver X ⟶ X},
      c ≫ q ▷ _ = algHomEquivSpec w ≫ prodChart j R →
        (c ≫ fst _ _) ≫ q = algHomEquivSpec (w.comp ι) ≫ j := fun {w q} hw => by
    have := congrArg (· ≫ fst _ _) hw
    simpa [ι, algHomEquivSpec_comp] using this
  have hclose : DeRhamCrystal.IsFirstOrderClose (u.comp ι) (v.comp ι) :=
    DeRhamCrystal.isFirstOrderClose_of_firstOver j _ (hfst hv) (hfst hu)
  have hR : ∀ r : R, v (r ⊗ₜ 1) = u (r ⊗ₜ 1) := fun r => by
    have h₁ := congrArg (· ≫ snd _ _) hu
    have h₂ := congrArg (· ≫ snd _ _) hv
    simp only [Category.assoc, whiskerRight_snd, prodChart_snd, ← algHomEquivSpec_comp] at h₁ h₂
    exact DFunLike.congr_fun (algHomEquivSpec.injective (h₂.symm.trans h₁)) r
  set ε := v (coordinate R A) - u (coordinate R A)
  have hε : ε * ε = 0 := hclose _ _
  refine ⟨hε, ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : A →ₐ[k] T, ∀ a, g a = u (ι a) + ε * u (ι (D a)) :=
    ⟨AlgHom.ofLinearMap ((u.comp ι).toLinearMap +
      LinearMap.mulLeft k ε ∘ₗ (u.comp ι).toLinearMap ∘ₗ (D : A →ₗ[k] A))
      (by simp) fun a b => by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, map_add,
          map_mul]
        linear_combination (-(u.comp ι (D a) * u.comp ι (D b))) * hε,
      fun a => rfl⟩
  let I : Ideal T := Ideal.span (Set.range fun a => v (ι a) - u (ι a))
  have hεI : ε ∈ I := Ideal.subset_span ⟨_, rfl⟩
  have key : g = v.comp ι := by
    refine DerivedGeometry.DeRhamLine.algHom_ext_of_nilpotent_ideal (I := I) ⟨2, ?_⟩ (fun a => ?_)
      (by simp [hg, hD, ε, ι, ← Algebra.TensorProduct.one_def])
    · rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.span_mul_span', Ideal.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact hclose a b
    · rw [hg, AlgHom.comp_apply,
        show u (ι a) + ε * u (ι (D a)) - v (ι a) = ε * u (ι (D a)) - (v (ι a) - u (ι a)) by ring]
      exact I.sub_mem (I.mul_mem_right _ hεI) (Ideal.subset_span ⟨a, rfl⟩)
  intro b
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]; abel
  | tmul r a =>
    have hs : ∀ (w : R ⊗[k] A →ₐ[k] T) (x : A), w (r ⊗ₜ x) = w (r ⊗ₜ 1) * w (ι x) := fun w x => by
      rw [← map_mul]; simp [ι]
    rw [baseDerivation_tmul, hs v a, hs u a, hs u (D a), hR, ← AlgHom.comp_apply v, ← key, hg]
    ring

variable {r : AffineRestriction P (prodChart j R)} {δ : Derivation k r.torsor.A r.torsor.A}

/-- A point moved along the derivation over two close points. -/
theorem exists_displaced [IsSeparated X.hom] [Mono j.left]
    (hD : D (algebraMap (Polynomial k) A Polynomial.X) = 1)
    (hδ : r.torsor.IsConnectionOver (baseDerivation R D) δ) {T : Type u} [CommRing T] [Algebra k T]
    {F : r.torsor.A →ₐ[k] T} {v : R ⊗[k] A →ₐ[k] T}
    {c : (Spec (.of T)).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    (hu : c ≫ firstSnd X ▷ _ = (algHomEquivSpec F ≫ r.point) ≫ P.proj)
    (hv : c ≫ firstFst X ▷ _ = algHomEquivSpec v ≫ prodChart j R) :
    ∃ (G : r.torsor.A →ₐ[k] T) (e : T), e * e = 0 ∧
      e = v (coordinate R A) - F (algebraMap (R ⊗[k] A) r.torsor.A (coordinate R A)) ∧
      (∀ a, G a = F a + e * F (δ a)) ∧
      G.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A) = v := by
  obtain ⟨he, hv'⟩ := eq_add_coordinate_mul hD
    (hu.trans (SchemeTorsor.ConnectionAlongFst.algHomEquivSpec_point_proj r F)) hv
  set e := v (coordinate R A) -
    F.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A) (coordinate R A)
  refine ⟨AlgHom.ofLinearMap (F.toLinearMap +
    LinearMap.mulLeft k e ∘ₗ F.toLinearMap ∘ₗ (δ : r.torsor.A →ₗ[k] r.torsor.A))
    (by simp) (fun a b => ?_), e, he, rfl, fun a => rfl, AlgHom.ext fun b => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, map_add,
      map_mul]
    linear_combination (-(F (δ a) * F (δ b))) * he
  · refine Eq.trans ?_ (hv' b).symm
    show F (algebraMap _ _ b) + e * F (δ (algebraMap _ _ b)) = _
    rw [hδ.apply_algebraMap]
    rfl

variable [IsSeparated X.hom]

variable (r δ) in
/-- The point `x` is `p` moved by a multiple of square zero of the derivation. -/
def IsDisplacement {T : Type u} [CommRing T] [Algebra k T]
    (p x : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) : Prop :=
  ∃ (F G : r.torsor.A →ₐ[k] T) (e : T), algHomEquivSpec F ≫ r.point = p ∧
    algHomEquivSpec G ≫ r.point = x ∧ e * e = 0 ∧ ∀ a, G a = F a + e * F (δ a)

omit [Algebra (Polynomial k) A] [IsScalarTower k (Polynomial k) A]
    [Algebra.FormallyEtale (Polynomial k) A] [IsSeparated X.hom] in
/-- A displacement is natural in the algebra of values. -/
theorem IsDisplacement.comp {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    {p x : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot} (h : IsDisplacement r δ p x)
    (φ : T →ₐ[k] T') :
    IsDisplacement r δ (algHomEquivSpec φ ≫ p) (algHomEquivSpec φ ≫ x) := by
  obtain ⟨F, G, e, rfl, rfl, he, hG⟩ := h
  exact ⟨φ.comp F, φ.comp G, φ e, algHomEquivSpec_comp_assoc _ _ _,
    algHomEquivSpec_comp_assoc _ _ _, by rw [← map_mul, he, map_zero], fun a => by simp [hG]⟩

omit [Algebra (Polynomial k) A] [IsScalarTower k (Polynomial k) A]
    [Algebra.FormallyEtale (Polynomial k) A] [IsSeparated X.hom] in
/-- A displacement commutes with the action. -/
theorem IsDisplacement.act (hδ : r.torsor.coaction.IsEquivariant r.torsor.coaction δ.toLinearMap)
    {T : Type u} [CommRing T] [Algebra k T]
    {p x : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot} (h : IsDisplacement r δ p x)
    (g : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (Spec (.of H)).asOver (Spec (.of k))) :
    IsDisplacement r δ (lift p g ≫ P.act) (lift x g ≫ P.act) := by
  obtain ⟨F, G, e, rfl, rfl, he, hG⟩ := h
  obtain ⟨γ, rfl⟩ := algHomEquivSpec.surjective g
  refine ⟨_, _, e, (r.lift_act F (toConv γ)).symm, (r.lift_act G (toConv γ)).symm, he, fun a => ?_⟩
  rw [RightComodule.IsAlgebraCoaction.act_apply, RightComodule.IsAlgebraCoaction.act_apply,
    RightComodule.IsAlgebraCoaction.act_apply,
    show r.torsor.coaction.coact (δ a) = _ from (hδ.apply a).symm]
  induction r.torsor.coaction.coact a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; ring
  | tmul x y => simp [hG]; ring

/-- Displacements over two close points exist and are unique. -/
theorem existsUnique_displacement [IsIso j]
    (hD : D (algebraMap (Polynomial k) A Polynomial.X) = 1)
    (hδ : r.torsor.IsConnectionOver (baseDerivation R D) δ) {T : Type u} [CommRing T] [Algebra k T]
    (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k)))
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) (hp : p ≫ P.proj = c ≫ firstSnd X ▷ _) :
    ∃! x : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot,
      x ≫ P.proj = c ≫ firstFst X ▷ _ ∧ IsDisplacement r δ p x := by
  obtain ⟨u, hu⟩ := exists_algHom_prodChart (j := j) (c ≫ firstSnd X ▷ _)
  obtain ⟨v, hv⟩ := exists_algHom_prodChart (j := j) (c ≫ firstFst X ▷ _)
  obtain ⟨F, rfl, -⟩ := r.exists_algHom p u (hp.trans hu.symm)
  obtain ⟨G, e, he, he', hG, hGv⟩ := exists_displaced hD hδ (F := F) hp.symm hv.symm
  refine ⟨_, ⟨by rw [SchemeTorsor.ConnectionAlongFst.algHomEquivSpec_point_proj, hGv, hv],
    F, G, e, rfl, rfl, he, hG⟩, ?_⟩
  rintro x ⟨hx, F', G', e₁, hF', rfl, -, hG'⟩
  obtain rfl : F' = F := r.algHom_ext hF' (algHom_ext_prodChart (j := j) (by
    rw [← SchemeTorsor.ConnectionAlongFst.algHomEquivSpec_point_proj,
      ← SchemeTorsor.ConnectionAlongFst.algHomEquivSpec_point_proj, hF']))
  have hb := algHom_ext_prodChart (j := j)
    ((SchemeTorsor.ConnectionAlongFst.algHomEquivSpec_point_proj r G').symm.trans
      (hx.trans hv.symm))
  have he₁ : e₁ = e := by
    rw [he', ← hb]
    simp [hG', hδ.apply_algebraMap, hD, ← Algebra.TensorProduct.one_def]
  rw [show G' = G from AlgHom.ext fun a => by rw [hG, hG', he₁]]

/-- **An equivariant derivation over the vector field is that of a connection.** -/
theorem exists_hasDerivation [IsIso j] (hD : D (algebraMap (Polynomial k) A Polynomial.X) = 1)
    (hδ : r.torsor.IsConnectionOver (baseDerivation R D) δ) :
    ∃ C : P.ConnectionAlongFst, C.HasDerivation r δ := by
  obtain ⟨e, he, hC⟩ := exists_pullbackIso_of_moved (d := firstDiag X ▷ _)
    SchemeTorsor.firstDiag_whisker_snd SchemeTorsor.firstDiag_whisker_fst
    (fun T _ _ p x => IsDisplacement r δ p x)
    (fun T _ _ c p hp => existsUnique_displacement hD hδ c p hp)
    (fun h φ => IsDisplacement.comp h φ) (fun h g => IsDisplacement.act hδ.isEquivariant h g)
    fun T _ _ p => by
      obtain ⟨u, hu⟩ := exists_algHom_prodChart (j := j) (p ≫ P.proj)
      obtain ⟨F, hF, -⟩ := r.exists_algHom p u hu.symm
      exact ⟨F, F, 0, hF, hF, zero_mul 0, fun a => by simp⟩
  exact ⟨⟨e, he⟩, fun T _ _ F G e₀ he₀ hG c hp hc =>
    hC T c _ _ hp hc.symm ⟨F, G, e₀, rfl, rfl, he₀, hG⟩⟩

omit [Algebra (Polynomial k) A] [IsScalarTower k (Polynomial k) A]
    [Algebra.FormallyEtale (Polynomial k) A] in
/-- **A map intertwining the derivations commutes with the connections.** -/
theorem commutes_of_isRestriction {X' : Over (Spec (CommRingCat.of k))} [IsSeparated X'.hom]
    {A' : Type u} [CommRing A'] [Algebra k A'] [Algebra (Polynomial k) A']
    [IsScalarTower k (Polynomial k) A'] [Algebra.FormallyEtale (Polynomial k) A']
    {j' : (Spec (.of A')).asOver (Spec (.of k)) ⟶ X'} [IsIso j'] {R' : Type u} [CommRing R']
    [Algebra k R'] {D' : Derivation k A' A'}
    (hD' : D' (algebraMap (Polynomial k) A' Polynomial.X) = 1)
    {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X' ⊗ (Spec (.of R')).asOver (Spec (.of k)))}
    {r' : AffineRestriction P' (prodChart j' R')} {δ' : Derivation k r'.torsor.A r'.torsor.A}
    (hδ' : r'.torsor.IsConnectionOver (baseDerivation R' D') δ')
    {C : P.ConnectionAlongFst} {C' : P'.ConnectionAlongFst}
    (hC : C.HasDerivation r δ) (hC' : C'.HasDerivation r' δ')
    {f : X' ⊗ (Spec (.of R')).asOver (Spec (.of k)) ⟶ X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    (m : SchemeTorsor.MapOver f P' P)
    {g : firstOver X' ⊗ (Spec (.of R')).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    {w₂ : g ≫ firstSnd X ▷ _ = firstSnd X' ▷ _ ≫ f} {w₁ : g ≫ firstFst X ▷ _ = firstFst X' ▷ _ ≫ f}
    {ψ : R ⊗[k] A →ₐ[k] R' ⊗[k] A'} {φ : AffineTorsor.Hom ψ r.torsor r'.torsor}
    (hφ : algHomEquivSpec φ.toAlgHom ≫ r.point = r'.point ≫ m.hom) {h : R' ⊗[k] A'}
    (hres : φ.IsRestriction h δ δ') :
    m.Commutes g w₂ w₁ C'.iso C.iso := by
  refine m.commutes_of_pointAlong fun T _ _ c p hp => ?_
  obtain ⟨u, hu⟩ := exists_algHom_prodChart (j := j') (c ≫ firstSnd X' ▷ _)
  obtain ⟨v, hv⟩ := exists_algHom_prodChart (j := j') (c ≫ firstFst X' ▷ _)
  obtain ⟨F, rfl, hFu⟩ := r'.exists_algHom p u (hp.trans hu.symm)
  obtain ⟨G, e, he, -, hG, hGv⟩ := exists_displaced hD' hδ' (F := F) hp.symm hv.symm
  have hc : c ≫ firstFst X' ▷ _ = (algHomEquivSpec G ≫ r'.point) ≫ P'.proj := by
    rw [SchemeTorsor.ConnectionAlongFst.algHomEquivSpec_point_proj, hGv, hv]
  have hpm : ∀ x : r'.torsor.A →ₐ[k] T, (algHomEquivSpec x ≫ r'.point) ≫ m.hom =
      algHomEquivSpec (x.comp φ.toAlgHom) ≫ r.point := fun x => by
    rw [algHomEquivSpec_comp_assoc, hφ, Category.assoc]
  rw [hC' T F G e he hG c hp hc, hpm]
  refine Eq.symm ((SchemeTorsor.pointAlong_congr C.iso _ _ _ rfl (hpm F)).trans ?_)
  refine hC T (F.comp φ.toAlgHom) (G.comp φ.toAlgHom) (e * F (algebraMap _ r'.torsor.A h))
    (by rw [mul_mul_mul_comm, he, zero_mul]) (fun a => ?_) _ _ ?_
  · rw [AlgHom.comp_apply, hG, hres, map_mul]
    simp [mul_assoc]
  · rw [Category.assoc, w₁, reassoc_of% hc, ← hpm]
    simp only [Category.assoc, m.isPullback.w]

end SatakeTheory.RankOne.LanglandsSpectral

end

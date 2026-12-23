import Canon.Lemmas.AlgebraicGeometry.PointwisePullback
import Canon.Lemmas.SatakeTheory.Unique.Values.JetArcs

/-!
# Families of lattices moved by all jets

All jets of arcs act on a family of points of the lattice ambient.  The family of the moved points
is cartesian over the projection of the jets and over their action.  Its fibre at a point that the
jets fix is the space of jets.

## Main definitions

* `SatakeTheory.OneLabel.pointJet`: the jets given by the points of the algebra of jets.
* `SatakeTheory.OneLabel.jetOrbit`: the family of the moved points.

## Main results

* `SatakeTheory.OneLabel.map_jetOrbit`: its points.
* `SatakeTheory.OneLabel.isPullback_jetOrbit_projection`: the square over the projection.
* `SatakeTheory.OneLabel.exists_isPullback_jetOrbit`: the square over the action.
* `SatakeTheory.OneLabel.isPullback_jetOrbit_of_fixed`: the fibre at a fixed point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement Opposite TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Jets

variable [Algebra.FormallySmooth k H] {m : ℕ} {R S : CommAlgCat.{u} k}

/-- The jet of a map on the algebra of jets. -/
def pointJet (φ : JetAlgebra k H m →ₐ[k] R) : DiscJet k H R m :=
  (DiscChange.id R).jet m (jetArc φ)

/-- Jets of arcs come from the algebra of jets. -/
theorem exists_pointJet_eq (a : ArcGroup k H R) :
    ∃ φ : JetAlgebra k H m →ₐ[k] R, pointJet φ = (DiscChange.id R).jet m a := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_map_comp_universalJet (k := k) (m := m)
    ((TruncatedDisc.ofSeries.restrictScalars k).comp a.val.ofConv)
  refine ⟨φ, DiscJet.ext ((factor_jet_id _).trans (factor_jet_id _).symm) (Units.ext
    (WithConv.ofConv_injective (AlgHom.ext fun a ↦ TruncatedDisc.ext_coeff fun n hn ↦ ?_)))⟩
  have h := congrArg (TruncatedDisc.coeff n) (AlgHom.congr_fun hφ a)
  rw [AlgHom.comp_apply, TruncatedDisc.coeff_map _ hn, coeff_universalJet hn] at h
  exact (TruncatedDisc.coeff_ofSeries hn _).trans ((coeff_jetArc φ a hn).trans h)

theorem pointJet_injective : Function.Injective (pointJet : (JetAlgebra k H m →ₐ[k] R) → _) := by
  intro φ ψ h
  refine JetAlgebra.algHom_ext fun a n hn ↦ ?_
  have h₁ := congrArg (fun g : DiscJet k H R m ↦ TruncatedDisc.coeff n (g.arc.val.ofConv a)) h
  rw [← coeff_jetArc φ a hn, ← coeff_jetArc ψ a hn]
  exact (TruncatedDisc.coeff_ofSeries hn _).symm.trans
    (h₁.trans (TruncatedDisc.coeff_ofSeries hn _))

theorem map_pointJet (f : R ⟶ S) (φ : JetAlgebra k H m →ₐ[k] R) :
    DiscJet.map f.hom (pointJet φ) = pointJet (f.hom.comp φ) :=
  (map_jet_id f _).trans (congrArg _ (map_jetArc φ f.hom))

/-- The jets of arcs form a group. -/
theorem exists_pointJet_eq_mul (φ ψ : JetAlgebra k H m →ₐ[k] R) :
    ∃ χ : JetAlgebra k H m →ₐ[k] R, pointJet χ = pointJet φ * pointJet ψ := by
  obtain ⟨χ, hχ⟩ := exists_pointJet_eq (m := m) (jetArc φ * jetArc ψ)
  exact ⟨χ, hχ.trans (jet_id_mul _ _)⟩

theorem exists_pointJet_mul_eq (φ ψ : JetAlgebra k H m →ₐ[k] R) :
    ∃ χ : JetAlgebra k H m →ₐ[k] R, pointJet φ * pointJet χ = pointJet ψ := by
  obtain ⟨χ, hχ⟩ := exists_pointJet_eq (m := m) ((jetArc φ)⁻¹ * jetArc ψ)
  refine ⟨χ, ?_⟩
  rw [hχ, pointJet, ← jet_id_mul, mul_inv_cancel_left, pointJet]

end Jets

variable {ρ : MatrixRealisation k H} {N : ℕ} {A : CommAlgCat.{u} k}

/-- The points of a family over an algebra are pairs. -/
theorem familyPoint_injective {K R : CommAlgCat.{u} k}
    {x x' : (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient N k} {φ φ' : K →ₐ[k] R}
    (h : familyPoint ρ N x φ = familyPoint ρ N x' φ') : x = x' ∧ φ = φ' := by
  refine ⟨by rw [← familyPoint_projection ρ x φ, h, familyPoint_projection], ?_⟩
  have e := familyPoint_hom ρ x φ
  rw [h, familyPoint_hom] at e
  exact AlgHom.coe_ringHom_injective congr(($(Spec.map_injective e)).hom).symm

variable (k H N A) in
/-- The functions on the product of the jets and a family. -/
abbrev jetProduct : CommAlgCat.{u} k := .of k (JetAlgebra k H (2 * N) ⊗[k] A)

variable (k H N A) in
/-- The projection to the family. -/
abbrev jetProductSnd : A ⟶ jetProduct k H N A :=
  CommAlgCat.ofHom (includeRight : A →ₐ[k] JetAlgebra k H (2 * N) ⊗[k] A)

variable (y : (algSpec (.of k)).obj (op A) ⟶ ρ.latticeAmbient N k)

/-- The points of a family, moved by all jets. -/
def jetOrbit : (algSpec (.of k)).obj (op (jetProduct k H N A)) ⟶ ρ.latticeAmbient N k :=
  familyPoint ρ N (K := .of k (JetAlgebra k H (2 * N))) (R := jetProduct k H N A)
    ((algSpec (.of k)).map (jetProductSnd k H N A).op ≫ y) includeLeft ≫ ρ.ambientAction N

/-- The family of the moved points over the jets. -/
def jetOrbitFamily : (algSpec (.of k)).obj (op (jetProduct k H N (jetProduct k H N A))) ⟶
    ambientFamily ρ N (.of k (JetAlgebra k H (2 * N))) :=
  familyPoint ρ N (R := jetProduct k H N (jetProduct k H N A))
    ((algSpec (.of k)).map (jetProductSnd k H N (jetProduct k H N A)).op ≫ jetOrbit y) includeLeft

theorem map_jetOrbitFamily {R : CommAlgCat.{u} k}
    (v : jetProduct k H N (jetProduct k H N A) ⟶ R) :
    (algSpec (.of k)).map v.op ≫ jetOrbitFamily y = familyPoint ρ N
      ((algSpec (.of k)).map (jetProductSnd k H N (jetProduct k H N A) ≫ v).op ≫ jetOrbit y)
        (v.hom.comp includeLeft) := by
  refine (map_familyPoint ρ _ _ v).trans ?_
  rw [← Category.assoc, ← Functor.map_comp]
  rfl

/-- **The moved family is cartesian over the projection of the jets.** -/
theorem isPullback_jetOrbit_projection :
    IsPullback ((algSpec (.of k)).map (jetProductSnd k H N (jetProduct k H N A)).op)
      (jetOrbitFamily y) (jetOrbit y) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) := by
  have : (algSpec (.of k)).Full := algSpec.instFull
  have : (algSpec (.of k)).Faithful := algSpec.instFaithful
  refine Scheme.isPullback_of_existsUnique (familyPoint_projection ρ _ _).symm fun R x z h ↦ ?_
  obtain ⟨v, rfl⟩ := (algSpec (.of k)).map_surjective x
  obtain ⟨z, φ, rfl⟩ := exists_familyPoint (K := .of k (JetAlgebra k H (2 * N))) ρ z
  have h : (algSpec (.of k)).map v ≫ jetOrbit y = z := h.trans (familyPoint_projection ρ _ _)
  subst h
  let w : jetProduct k H N (jetProduct k H N A) ⟶ R :=
    CommAlgCat.ofHom (Algebra.TensorProduct.productMap φ v.unop.hom)
  have hl : w.hom.comp includeLeft = φ := Algebra.TensorProduct.productMap_left φ v.unop.hom
  have hr : jetProductSnd k H N (jetProduct k H N A) ≫ w = v.unop :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right φ v.unop.hom)
  refine ⟨(algSpec (.of k)).map w.op, ⟨?_, ?_⟩, fun t ⟨h₁, h₂⟩ ↦ ?_⟩
  · rw [← Functor.map_comp, ← op_comp, hr]
    rfl
  · dsimp only
    rw [map_jetOrbitFamily, hr, hl]
    rfl
  · obtain ⟨t, rfl⟩ := (algSpec (.of k)).map_surjective t
    rw [← Functor.map_comp] at h₁
    have h₁ := (algSpec (.of k)).map_injective h₁
    have h₂ := (familyPoint_injective ((map_jetOrbitFamily y t.unop).symm.trans h₂)).2
    refine congrArg _ (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (Algebra.TensorProduct.ext ?_ ?_)))
    · exact h₂.trans hl.symm
    · exact congrArg (fun g ↦ g.unop.hom) (h₁.trans (congrArg Quiver.Hom.op hr.symm))

variable [Algebra.FormallySmooth k H]

/-- The points of the moved family. -/
theorem map_jetOrbit {R : CommAlgCat.{u} k} (v : jetProduct k H N A ⟶ R) :
    (algSpec (.of k)).map v.op ≫ jetOrbit y =
      (ρ.discJetPoints N).act R (pointJet (v.hom.comp includeLeft))
        ((algSpec (.of k)).map (jetProductSnd k H N A ≫ v).op ≫ y) := by
  have h := map_familyPoint ρ (K := .of k (JetAlgebra k H (2 * N)))
    ((algSpec (.of k)).map (jetProductSnd k H N A).op ≫ y) includeLeft v
  rw [jetOrbit, ← Category.assoc, h, familyPoint_ambientAction, ← Category.assoc,
    ← Functor.map_comp]
  rfl

theorem act_pointJet_mul {R : CommAlgCat.{u} k} {φ ψ χ : JetAlgebra k H (2 * N) →ₐ[k] R}
    (h : pointJet χ = pointJet φ * pointJet ψ)
    (x : (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient N k) :
    (ρ.discJetPoints N).act R (pointJet χ) x =
      (ρ.discJetPoints N).act R (pointJet φ) ((ρ.discJetPoints N).act R (pointJet ψ) x) := by
  rw [h]
  exact congrFun (map_mul ((ρ.discJetPoints N).act R) (pointJet φ) (pointJet ψ)) x

theorem act_pointJet_injective {R : CommAlgCat.{u} k} (φ : JetAlgebra k H (2 * N) →ₐ[k] R) :
    Function.Injective ((ρ.discJetPoints N).act R (pointJet φ)) := by
  have h : (ρ.discJetPoints N).act R (pointJet φ)⁻¹ * (ρ.discJetPoints N).act R (pointJet φ) = 1 :=
    (map_mul ((ρ.discJetPoints N).act R) _ _).symm.trans
      ((congrArg _ (inv_mul_cancel (pointJet φ))).trans (map_one _))
  exact Function.LeftInverse.injective (g := (ρ.discJetPoints N).act R (pointJet φ)⁻¹) (congrFun h)

/-- **The moved family is cartesian over the action of the jets**, with the same projection to the
family. -/
theorem exists_isPullback_jetOrbit :
    ∃ μ : jetProduct k H N A ⟶ jetProduct k H N (jetProduct k H N A),
      jetProductSnd k H N A ≫ μ =
        jetProductSnd k H N A ≫ jetProductSnd k H N (jetProduct k H N A) ∧
      IsPullback ((algSpec (.of k)).map μ.op) (jetOrbitFamily y) (jetOrbit y)
        (ρ.ambientAction N) := by
  have : (algSpec (.of k)).Full := algSpec.instFull
  have : (algSpec (.of k)).Faithful := algSpec.instFaithful
  let C := jetProduct k H N (jetProduct k H N A)
  let i₁ : JetAlgebra k H (2 * N) →ₐ[k] C := includeLeft
  let i₂ : JetAlgebra k H (2 * N) →ₐ[k] C :=
    (jetProductSnd k H N (jetProduct k H N A)).hom.comp includeLeft
  obtain ⟨χ, hχ⟩ := exists_pointJet_eq_mul i₁ i₂
  let μ : jetProduct k H N A ⟶ C := CommAlgCat.ofHom (Algebra.TensorProduct.productMap χ
    (jetProductSnd k H N A ≫ jetProductSnd k H N (jetProduct k H N A)).hom)
  have hμ₁ : μ.hom.comp includeLeft = χ := Algebra.TensorProduct.productMap_left χ _
  have hμ : jetProductSnd k H N A ≫ μ =
      jetProductSnd k H N A ≫ jetProductSnd k H N (jetProduct k H N A) :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right χ _)
  have he {R : CommAlgCat.{u} k} (w : C ⟶ R) : pointJet ((μ ≫ w).hom.comp includeLeft) =
      pointJet (w.hom.comp i₁) * pointJet (w.hom.comp i₂) := by
    refine (congrArg pointJet (congrArg w.hom.comp hμ₁)).trans ?_
    rw [← map_pointJet, hχ, map_mul, map_pointJet, map_pointJet]
  have hact {R : CommAlgCat.{u} k} (w : C ⟶ R) : (algSpec (.of k)).map (μ ≫ w).op ≫ jetOrbit y =
      ((algSpec (.of k)).map w.op ≫ jetOrbitFamily y) ≫ ρ.ambientAction N := by
    rw [map_jetOrbit, map_jetOrbitFamily, familyPoint_ambientAction, map_jetOrbit]
    refine (act_pointJet_mul (he w) _).trans ?_
    rw [← Category.assoc (jetProductSnd k H N A), hμ, Category.assoc]
    rfl
  refine ⟨μ, hμ, Scheme.isPullback_of_existsUnique (by simpa using hact (𝟙 C)) fun R x z h ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (algSpec (.of k)).map_surjective x
  obtain ⟨z, φ, rfl⟩ := exists_familyPoint (K := .of k (JetAlgebra k H (2 * N))) ρ z
  obtain ⟨ψ, hψ⟩ := exists_pointJet_mul_eq φ (v.unop.hom.comp includeLeft)
  let w : C ⟶ R := CommAlgCat.ofHom (Algebra.TensorProduct.productMap φ
    (Algebra.TensorProduct.productMap ψ (jetProductSnd k H N A ≫ v.unop).hom))
  have hw₁ : w.hom.comp i₁ = φ := Algebra.TensorProduct.productMap_left φ _
  have hw₂ : w.hom.comp i₂ = ψ :=
    (congrArg (AlgHom.comp · includeLeft) (Algebra.TensorProduct.productMap_right φ _)).trans
      (Algebra.TensorProduct.productMap_left ψ _)
  have hw₃ : (jetProductSnd k H N A ≫ jetProductSnd k H N (jetProduct k H N A)) ≫ w =
      jetProductSnd k H N A ≫ v.unop := CommAlgCat.hom_ext <|
    (congrArg (AlgHom.comp · includeRight) (Algebra.TensorProduct.productMap_right φ _)).trans
      (Algebra.TensorProduct.productMap_right ψ _)
  have hw : μ ≫ w = v.unop := by
    refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext (pointJet_injective ?_) ?_)
    · rw [he, hw₁, hw₂, hψ]
    · exact congrArg CommAlgCat.Hom.hom ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ w) hμ).trans hw₃))
  refine ⟨(algSpec (.of k)).map w.op, ⟨?_, ?_⟩, fun t ⟨h₁, h₂⟩ ↦ ?_⟩
  · rw [← Functor.map_comp, ← op_comp, hw]
    rfl
  · have e := hact w
    rw [hw, Quiver.Hom.op_unop, map_jetOrbitFamily, familyPoint_ambientAction] at e
    have h := h.trans (familyPoint_ambientAction ρ φ z)
    change _ = (ρ.discJetPoints N).act R (pointJet (w.hom.comp i₁)) _ at e
    rw [hw₁] at e
    have e := act_pointJet_injective φ (e.symm.trans h)
    refine (map_jetOrbitFamily y w).trans ?_
    rw [e]
    exact congrArg _ hw₁
  · obtain ⟨t, rfl⟩ := (algSpec (.of k)).map_surjective t
    rw [← Functor.map_comp] at h₁
    have h₁ := (algSpec (.of k)).map_injective h₁
    have h₁ : μ ≫ t.unop = v.unop := congrArg Quiver.Hom.unop h₁
    have h₂ : t.unop.hom.comp i₁ = φ :=
      (familyPoint_injective ((map_jetOrbitFamily y t.unop).symm.trans h₂)).2
    have h₃ : pointJet (t.unop.hom.comp i₂) = pointJet (w.hom.comp i₂) := by
      have e := he t.unop
      rw [h₁, ← hw, he, h₂, hw₁] at e
      exact (mul_left_cancel e).symm
    have h₄ : (jetProductSnd k H N A ≫ jetProductSnd k H N (jetProduct k H N A)) ≫ t.unop =
        (jetProductSnd k H N A ≫ jetProductSnd k H N (jetProduct k H N A)) ≫ w := by
      rw [hw₃, ← hμ, Category.assoc, h₁]
    exact congrArg _ (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (Algebra.TensorProduct.ext
      (h₂.trans hw₁.symm) (Algebra.TensorProduct.ext (pointJet_injective h₃)
        (congrArg CommAlgCat.Hom.hom h₄)))))

/-- **The fibre of the moved family at a fixed point** of a monomorphism is the jets. -/
theorem isPullback_jetOrbit_of_fixed [Mono y] (ε : A ⟶ .of k k)
    (h : ∀ (R : CommAlgCat.{u} k) (φ : JetAlgebra k H (2 * N) →ₐ[k] R) (c : .of k k ⟶ R),
      (ρ.discJetPoints N).act R (pointJet φ) ((algSpec (.of k)).map (ε ≫ c).op ≫ y) =
        (algSpec (.of k)).map (ε ≫ c).op ≫ y) :
    ∃ s : jetProduct k H N A ⟶ .of k (JetAlgebra k H (2 * N)),
      jetProductSnd k H N A ≫ s = ε ≫ CommAlgCat.ofHom (Algebra.ofId k _) ∧
      IsPullback ((algSpec (.of k)).map s.op)
        ((algSpec (.of k)).map (CommAlgCat.ofHom (Algebra.ofId k (JetAlgebra k H (2 * N)))).op)
        (jetOrbit y) ((algSpec (.of k)).map ε.op ≫ y) := by
  have : (algSpec (.of k)).Full := algSpec.instFull
  have : (algSpec (.of k)).Faithful := algSpec.instFaithful
  let J : CommAlgCat.{u} k := .of k (JetAlgebra k H (2 * N))
  let i : CommAlgCat.of k k ⟶ J := CommAlgCat.ofHom (Algebra.ofId k J)
  let s : jetProduct k H N A ⟶ J := CommAlgCat.ofHom
    (Algebra.TensorProduct.productMap (AlgHom.id k (JetAlgebra k H (2 * N))) (ε ≫ i).hom)
  have hs₁ : s.hom.comp includeLeft = AlgHom.id k (JetAlgebra k H (2 * N)) :=
    Algebra.TensorProduct.productMap_left _ _
  have hs₂ : jetProductSnd k H N A ≫ s = ε ≫ i :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _)
  refine ⟨s, hs₂, Scheme.isPullback_of_existsUnique ?_ fun R x z e ↦ ?_⟩
  · rw [map_jetOrbit, hs₂, h, op_comp, Functor.map_comp, Category.assoc]
  · obtain ⟨v, rfl⟩ := (algSpec (.of k)).map_surjective x
    obtain ⟨c, rfl⟩ := (algSpec (.of k)).map_surjective z
    let v₁ : J ⟶ R := CommAlgCat.ofHom (v.unop.hom.comp includeLeft)
    have hc (c' : CommAlgCat.of k k ⟶ R) : c' = c.unop :=
      CommAlgCat.hom_ext (Subsingleton.elim _ _)
    have hv : jetProductSnd k H N A ≫ v.unop = ε ≫ c.unop := by
      have h₁ := (map_jetOrbit y v.unop).symm.trans (e.trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ y) ((algSpec (.of k)).map_comp c ε.op).symm)))
      have h₂ := act_pointJet_injective _ (h₁.trans (h R v₁.hom c.unop).symm)
      exact Quiver.Hom.op_inj ((algSpec (.of k)).map_injective ((cancel_mono y).1 h₂))
    have hs : s ≫ v₁ = v.unop := by
      refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext ?_ ?_)
      · exact (congrArg v₁.hom.comp hs₁).trans (AlgHom.comp_id _)
      · refine congrArg CommAlgCat.Hom.hom 
          (?_ : jetProductSnd k H N A ≫ s ≫ v₁ = jetProductSnd k H N A ≫ v.unop)
        rw [← Category.assoc, hs₂, hv, Category.assoc, hc (i ≫ v₁)]
    refine ⟨(algSpec (.of k)).map v₁.op, ⟨?_, ?_⟩, fun t ⟨h₁, _⟩ ↦ ?_⟩
    · rw [← Functor.map_comp, ← op_comp, hs]
      rfl
    · rw [← Functor.map_comp, ← op_comp, hc (_ ≫ v₁)]
      rfl
    · obtain ⟨t, rfl⟩ := (algSpec (.of k)).map_surjective t
      rw [← Functor.map_comp] at h₁
      have h₁ : s ≫ t.unop = v.unop :=
        congrArg Quiver.Hom.unop ((algSpec (.of k)).map_injective h₁)
      refine congrArg _ (Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_))
      exact ((AlgHom.comp_id _).symm.trans (congrArg t.unop.hom.comp hs₁.symm)).trans
        (congrArg (fun f : jetProduct k H N A ⟶ R ↦ f.hom.comp
          (includeLeft : JetAlgebra k H (2 * N) →ₐ[k] JetAlgebra k H (2 * N) ⊗[k] A)) h₁)

end SatakeTheory.OneLabel

end

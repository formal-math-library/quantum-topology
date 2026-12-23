import Canon.Lemmas.MainEquivalence.Covectors.SplitThickenings
import Canon.Lemmas.MainEquivalence.Uniformisation.Glueing

/-!
# The values of covectors on reglued bundles

A covector at a bundle that is glued from a torsor on the open part and a disc takes values on the
deformations of the torsor and of its point. A loop which is trivial at the point shifts these
values by a number that depends on its first-order part only.

## Main definitions and results

* `ClassicalLanglands.Glueing.value`: the value on a deformation of the torsor.
* `ClassicalLanglands.Glueing.loopValue`: the value on a loop.
* `ClassicalLanglands.Glueing.value_moveTo`: how loops shift the values.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped MonObj

namespace ClassicalLanglands

variable {k : Type u} [Field k]

/-- The dual numbers over an algebra. -/
abbrev dualNumbers (K : CommAlgCat.{u} k) : CommAlgCat.{u} k :=
  CommAlgCat.of k (DualNumber K)

/-- The constant dual numbers. -/
abbrev toDualNumbers (K : CommAlgCat.{u} k) : K ⟶ dualNumbers K :=
  CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k K K)

/-- The constant term of a dual number. -/
abbrev ofDualNumbers (K : CommAlgCat.{u} k) : dualNumbers K ⟶ K :=
  CommAlgCat.ofHom (TrivSqZeroExt.fstHom k K K)

section ExtensionMap

variable (K : CommAlgCat.{u} k) {M N L : Type u} [AddCommGroup M] [Module k M] [Module K M]
  [Module Kᵐᵒᵖ M] [IsCentralScalar K M] [IsScalarTower k K M] [AddCommGroup N] [Module k N]
  [Module K N] [Module Kᵐᵒᵖ N] [IsCentralScalar K N] [IsScalarTower k K N] [AddCommGroup L]
  [Module k L] [Module K L] [Module Kᵐᵒᵖ L] [IsCentralScalar K L] [IsScalarTower k K L]

/-- The map of trivial square-zero extensions of a linear map. -/
def extensionMap (f : M →ₗ[K] N) :
    CommAlgCat.of k (TrivSqZeroExt K M) ⟶ CommAlgCat.of k (TrivSqZeroExt K N) :=
  CommAlgCat.ofHom ((TrivSqZeroExt.map f).restrictScalars k)

theorem extensionMap_comp (f : M →ₗ[K] N) (g : N →ₗ[K] L) :
    extensionMap K f ≫ extensionMap K g = extensionMap K (g ∘ₗ f) :=
  CommAlgCat.hom_ext (AlgHom.ext fun a =>
    (AlgHom.congr_fun (TrivSqZeroExt.map_comp_map f g) a).symm)

theorem extensionMap_id : extensionMap K (LinearMap.id : M →ₗ[K] M) = 𝟙 _ :=
  CommAlgCat.hom_ext (AlgHom.ext fun a => AlgHom.congr_fun (TrivSqZeroExt.map_id (R' := K)) a)

theorem extensionMap_fst (f : M →ₗ[K] N) : extensionMap K f ≫
    CommAlgCat.ofHom (TrivSqZeroExt.fstHom k K N) = CommAlgCat.ofHom (TrivSqZeroExt.fstHom k K M) :=
  CommAlgCat.hom_ext (AlgHom.ext fun a => TrivSqZeroExt.fst_map f a)

theorem extensionMap_zero : extensionMap K (0 : M →ₗ[K] N) =
    CommAlgCat.ofHom (TrivSqZeroExt.fstHom k K M) ≫
      CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k K N) :=
  CommAlgCat.hom_ext (AlgHom.ext fun a => TrivSqZeroExt.ext (TrivSqZeroExt.fst_map _ a)
    (TrivSqZeroExt.snd_map _ a))

end ExtensionMap

/-- The derivation of the dual numbers. -/
def dualVector (K : CommAlgCat.{u} k) : tangentVectors (ofDualNumbers K).hom :=
  extensionVector k K K LinearMap.id

end ClassicalLanglands

namespace ClassicalLanglands.OffPoint

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : DiscCover X}

/-- The map of the constant deformation to the point. -/
def ofConstant (P : OffPoint G C) : P.push (toDualNumbers P.algebra) ⟶ P :=
  factor (P.toPush _) (𝟙 P) (ofDualNumbers P.algebra) rfl

@[reassoc (attr := simp)]
theorem toPush_ofConstant (P : OffPoint G C) :
    P.toPush (toDualNumbers P.algebra) ≫ P.ofConstant = 𝟙 P :=
  comp_factor _ _ _ _

end ClassicalLanglands.OffPoint

namespace ClassicalLanglands.Glueing

open OffPoint

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [QuasiCompact X.hom] {P Q R : OffPoint (LanglandsStatement.hopfGroup k H) C} {E : Glueing P}
  (φ : Covector (X := bunStack X (LanglandsStatement.hopfGroup k H)) E.toBun)

/-- The value of a covector of a glued bundle on the bundle glued from a torsor that maps to the
given one. -/
def value (m : Q ⟶ P) : tangentVectors m.map.hom →ₗ[P.algebra] P.algebra :=
  φ.toFun ((nonempty Q).some.hom E m)

/-- The value on any bundle glued from the torsor. -/
theorem toFun_hom (F : Glueing Q) (m : Q ⟶ P) (D : tangentVectors m.map.hom) :
    φ.toFun (F.hom E m) D = value φ m D := by
  refine φ.toFun_eq (m := F.hom (nonempty Q).some (𝟙 Q)) ?_ fun a => rfl
  exact (hom_comp _ _ _ _ _).trans (congrArg _ (Category.id_comp m))

/-- The values are compatible with maps of torsors. -/
theorem value_eq {m : Q ⟶ R} {n : R ⟶ P} {t : Q ⟶ P} (h : m ≫ n = t)
    {D : tangentVectors t.map.hom} {D' : tangentVectors n.map.hom}
    (hD : ∀ a, (D : Q.algebra →ₗ[k] P.algebra) a =
      (D' : R.algebra →ₗ[k] P.algebra) (m.map.hom a)) : value φ t D = value φ n D' := by
  refine φ.toFun_eq (m := (nonempty Q).some.hom (nonempty R).some m) ?_ hD
  exact (hom_comp _ _ _ _ _).trans (congrArg _ h)

/-- The value on the constant deformation moved by a loop that is trivial at the point. -/
def loopValue (g : C.meet.obj (op (dualNumbers P.algebra)) ⟶ LanglandsStatement.hopfGroup k H)
    (w : C.meet.map (ofDualNumbers P.algebra).op ≫ g = 1) : P.algebra :=
  value φ (moveTo P.ofConstant w) (dualVector P.algebra)

/-- The values are additive in the tangent vector, also when the summands come from other
torsors. -/
theorem value_add {Z Q₁ Q₂ Q₃ : OffPoint (LanglandsStatement.hopfGroup k H) C} {ζ : Z ⟶ P}
    {a₁ : Z ⟶ Q₁} {a₂ : Z ⟶ Q₂} {a₃ : Z ⟶ Q₃} {b₁ : Q₁ ⟶ P} {b₂ : Q₂ ⟶ P} {b₃ : Q₃ ⟶ P}
    (h₁ : a₁ ≫ b₁ = ζ) (h₂ : a₂ ≫ b₂ = ζ) (h₃ : a₃ ≫ b₃ = ζ) {D₁ : tangentVectors b₁.map.hom}
    {D₂ : tangentVectors b₂.map.hom} {D₃ : tangentVectors b₃.map.hom}
    (hD : ∀ z, (D₃ : Q₃.algebra →ₗ[k] P.algebra) (a₃.map.hom z) =
      (D₁ : Q₁.algebra →ₗ[k] P.algebra) (a₁.map.hom z) +
        (D₂ : Q₂.algebra →ₗ[k] P.algebra) (a₂.map.hom z)) :
    value φ b₃ D₃ = value φ b₁ D₁ + value φ b₂ D₂ := by
  have h {Q : OffPoint (LanglandsStatement.hopfGroup k H) C} {a : Z ⟶ Q} {b : Q ⟶ P}
      (h : a ≫ b = ζ) (D : tangentVectors b.map.hom) :
      (D : Q.algebra →ₗ[k] P.algebra) ∘ₗ a.map.hom.toLinearMap ∈ tangentVectors ζ.map.hom :=
    DerivedGeometry.comp_mem_tangentVectors _ D.2 fun z => by rw [← h]; rfl
  rw [← value_eq φ h₁ (D := ⟨_, h h₁ D₁⟩) fun _ => rfl,
    ← value_eq φ h₂ (D := ⟨_, h h₂ D₂⟩) fun _ => rfl,
    ← value_eq φ h₃ (D := ⟨_, h h₃ D₃⟩) fun _ => rfl, ← map_add]
  exact congrArg _ (Subtype.ext (LinearMap.ext hD))

section Shift

variable {δ : Q.algebra ⟶ dualNumbers P.algebra} (r : Q.push δ ⟶ P)
  (hr : r.map = ofDualNumbers P.algebra)
  {g : C.meet.obj (op (dualNumbers P.algebra)) ⟶ LanglandsStatement.hopfGroup k H}
  (w : C.meet.map r.map.op ≫ g = 1) (w' : C.meet.map (ofDualNumbers P.algebra).op ≫ g = 1)

include hr in
/-- Loops that are trivial at the point shift the values, over the dual numbers. -/
theorem value_push_moveTo {D : tangentVectors r.map.hom} (hD : ∀ a : DualNumber P.algebra,
    (D : DualNumber P.algebra →ₗ[k] P.algebra) a = a.snd) :
    value φ (moveTo r w) D = value φ r D + loopValue φ g w' := by
  let K := P.algebra
  let f := extensionMap K (LinearMap.inl K K K)
  let f' := extensionMap K (LinearMap.inr K K K)
  let s (L : K × K →ₗ[K] K) := extensionMap K L
  let l₁ := LinearMap.fst K K K
  let l₂ := LinearMap.snd K K K
  have hf₁ : f ≫ s l₁ = 𝟙 _ := (extensionMap_comp K _ _).trans (extensionMap_id K)
  have hf₂ : f ≫ s l₂ = ofDualNumbers K ≫ toDualNumbers K :=
    (extensionMap_comp K _ _).trans (extensionMap_zero K)
  have hf₃ : f ≫ s (l₁ + l₂) = 𝟙 _ := (extensionMap_comp K _ _).trans
    ((congrArg _ (LinearMap.ext fun a => add_zero a)).trans (extensionMap_id K))
  have hf'₁ : f' ≫ s l₁ = ofDualNumbers K ≫ toDualNumbers K :=
    (extensionMap_comp K _ _).trans (extensionMap_zero K)
  have hf'₂ : f' ≫ s l₂ = 𝟙 _ := (extensionMap_comp K _ _).trans (extensionMap_id K)
  have hf'₃ : f' ≫ s (l₁ + l₂) = 𝟙 _ := (extensionMap_comp K _ _).trans
    ((congrArg _ (LinearMap.ext fun a => zero_add a)).trans (extensionMap_id K))
  let a₁ : (Q.push δ).push f ⟶ Q.push δ := factor ((Q.push δ).toPush f) (𝟙 _) (s l₁) hf₁.symm
  let a₃ : (Q.push δ).push f ⟶ Q.push δ :=
    factor ((Q.push δ).toPush f) (𝟙 _) (s (l₁ + l₂)) hf₃.symm
  let a₂ : (Q.push δ).push f ⟶ P.push (toDualNumbers K) :=
    factor ((Q.push δ).toPush f) (r ≫ P.toPush _) (s l₂)
      ((congrArg (· ≫ toDualNumbers K) hr).trans hf₂.symm)
  have hs (L : K × K →ₗ[K] K) : s L ≫ ofDualNumbers K =
      CommAlgCat.ofHom (TrivSqZeroExt.fstHom k K (K × K)) := extensionMap_fst K L
  have h₃ : (Q.push δ).toPush f ≫ a₃ ≫ r = r :=
    (comp_factor_assoc _ _ _ _ _).trans (Category.id_comp r)
  have h₁ : a₁ ≫ r = a₃ ≫ r := OffPoint.hom_ext_of_factor ((Q.push δ).toPush f)
    ((congrArg (s l₁ ≫ ·) hr).trans ((hs _).trans ((hs _).symm.trans
      (congrArg (s (l₁ + l₂) ≫ ·) hr.symm))))
    (((comp_factor_assoc _ _ _ _ _).trans (Category.id_comp r)).trans h₃.symm)
  have h₂ : a₂ ≫ P.ofConstant = a₃ ≫ r := OffPoint.hom_ext_of_factor ((Q.push δ).toPush f)
    ((hs _).trans ((hs _).symm.trans (congrArg (s (l₁ + l₂) ≫ ·) hr.symm)))
    (((comp_factor_assoc _ _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (r ≫ ·) P.toPush_ofConstant).trans (Category.comp_id r)))).trans h₃.symm)
  have hm {A : CommAlgCat.{u} k} (a : CommAlgCat.of k (TrivSqZeroExt K (K × K)) ⟶ A)
      {b : dualNumbers K ⟶ A} (h : f' ≫ a = b) :
      C.meet.map a.op ≫ C.meet.map f'.op ≫ g = C.meet.map b.op ≫ g := by
    rw [← h, op_comp, Functor.map_comp, Category.assoc]
  have hg : C.meet.map (𝟙 (dualNumbers K)).op ≫ g = g := by simp
  exact value_add φ (a₁ := moveTo a₁ ((hm _ hf'₁).trans (by
      rw [op_comp, Functor.map_comp, Category.assoc, w', MonObj.comp_one])))
    (a₂ := moveHom a₂ ((hm _ hf'₂).trans hg)) (a₃ := moveHom a₃ ((hm _ hf'₃).trans hg))
    (OffPoint.Hom.ext (congrArg (·.map) h₁) (congrArg (·.torsor.hom) h₁))
    (OffPoint.Hom.ext (congrArg (·.map) h₂) (congrArg (·.torsor.hom) h₂)) rfl fun z => by
    refine (hD _).trans (Eq.trans ?_ (congrArg (· + _) (hD _).symm))
    exact (TrivSqZeroExt.snd_map (l₁ + l₂) z).trans (congrArg₂ (· + ·)
      (TrivSqZeroExt.snd_map l₁ z).symm (TrivSqZeroExt.snd_map l₂ z).symm)

end Shift

/-- **Loops that are trivial at the point shift the values.** -/
theorem value_moveTo (m : Q ⟶ P) {g : C.meet.obj (op Q.algebra) ⟶ LanglandsStatement.hopfGroup k H}
    (w : C.meet.map m.map.op ≫ g = 1) (D : tangentVectors m.map.hom)
    (w' : C.meet.map (ofDualNumbers P.algebra).op ≫
      C.meet.map (CommAlgCat.ofHom (expansionAlong m.map.hom D)).op ≫ g = 1) :
    value φ (moveTo m w) D = value φ m D + loopValue φ _ w' := by
  let K := P.algebra
  let δ : Q.algebra ⟶ dualNumbers K := CommAlgCat.ofHom (expansionAlong m.map.hom D)
  have hδ : m.map = δ ≫ ofDualNumbers K := CommAlgCat.hom_ext (AlgHom.ext fun a =>
    (fst_expansionAlong m.map.hom D a).symm)
  have hδ' (a) : (D : Q.algebra →ₗ[k] K) a = (dualVector K : dualNumbers K →ₗ[k] K) (δ.hom a) :=
    (snd_expansionAlong m.map.hom D a).symm
  let r : Q.push δ ⟶ P := factor (Q.toPush δ) m (ofDualNumbers K) hδ
  have hr : Q.toPush δ ≫ r = m := comp_factor _ _ _ _
  have h1 : value φ (moveTo m w) D = value φ (moveTo r w') (dualVector K) :=
    value_eq φ (m := moveHom (Q.toPush δ) rfl) (OffPoint.Hom.ext hδ.symm
      (congrArg (fun t => t.torsor.hom) hr)) hδ'
  have h2 : value φ m D = value φ r (dualVector K) := value_eq φ hr hδ'
  rw [h1, h2]
  exact value_push_moveTo φ r rfl w' w' fun _ => rfl

end ClassicalLanglands.Glueing

end

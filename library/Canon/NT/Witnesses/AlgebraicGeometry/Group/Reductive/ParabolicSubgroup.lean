import Canon.AlgebraicGeometry.Group.Reductive.ParabolicSubgroup
import Canon.AlgebraicGeometry.Group.Reductive.ParabolicSubgroup.Sanity

universe u

open CategoryTheory AlgebraicGeometry.AffineGroupScheme
open AlgebraicGeometry.AffineGroupScheme.ParabolicSubgroupExample.GL2Model

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Group.Reductive.ParabolicSubgroup

section Transport

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

omit [(G ⋙ forget GrpCat).IsCorepresentable] in
/-- `e.hom (e.inv x) = x` on points. -/
theorem hom_inv_apply (e : G ≅ G) (R : CommAlgCat.{u} k) (x : G.obj R) :
    (e.hom.app R).hom ((e.inv.app R).hom x) = x :=
  congrArg (fun f => GrpCat.Hom.hom f x) (e.inv_hom_id_app R)

omit [(G ⋙ forget GrpCat).IsCorepresentable] in
/-- `e.inv (e.hom x) = x` on points. -/
theorem inv_hom_apply (e : G ≅ G) (R : CommAlgCat.{u} k) (x : G.obj R) :
    (e.inv.app R).hom ((e.hom.app R).hom x) = x :=
  congrArg (fun f => GrpCat.Hom.hom f x) (e.hom_inv_id_app R)

/-- A composite of surjective morphisms of algebras is surjective. -/
private theorem surjective_hom_comp {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C)
    (hf : Function.Surjective f.hom) (hg : Function.Surjective g.hom) :
    Function.Surjective (f ≫ g).hom := by
  intro c
  obtain ⟨b, rfl⟩ := hg c
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨a, rfl⟩

/-- A morphism of algebras with a section is surjective. -/
private theorem surjective_hom_of_section {A B : CommAlgCat.{u} k} (i : B ⟶ A) (f : A ⟶ B)
    (h : i ≫ f = 𝟙 B) : Function.Surjective f.hom :=
  fun b => ⟨i.hom b, congrArg (fun φ : B ⟶ B => φ.hom b) h⟩

set_option maxHeartbeats 1000000 in
/-- The comorphisms of `e⁻¹` and `e` compose to the identity. -/
private theorem comorphism_inv_comp_hom (e : G ≅ G) :
    comorphism (Functor.whiskerRight e.inv (forget GrpCat)) ≫
      comorphism (Functor.whiskerRight e.hom (forget GrpCat)) = 𝟙 _ := by
  rw [← ReductiveExample.comorphism_comp, ← Functor.whiskerRight_comp, e.hom_inv_id,
    Functor.whiskerRight_id', ReductiveExample.comorphism_id]

set_option maxHeartbeats 1000000 in
/-- A closed embedding followed by an automorphism is a closed embedding. -/
theorem isClosedEmbedding_comp_iso {H : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [(H ⋙ forget GrpCat).IsCorepresentable] {f : H ⟶ G} (hf : IsClosedEmbedding f)
    (e : G ≅ G) : IsClosedEmbedding (f ≫ e.hom) := by
  unfold IsClosedEmbedding at hf ⊢
  rw [Functor.whiskerRight_comp, ReductiveExample.comorphism_comp]
  exact surjective_hom_comp _ _
    (surjective_hom_of_section _ _ (comorphism_inv_comp_hom e)) hf

/-- The closed subgroup `e(H)` for an automorphism `e` of `G`. -/
def transport (e : G ≅ G) (H : ClosedSubgroup G) : ClosedSubgroup G where
  group := H.group
  ι := H.ι ≫ e.hom
  isClosedEmbedding := isClosedEmbedding_comp_iso H.isClosedEmbedding e

/-- `x ∈ e(H)(R)` iff `e⁻¹(x) ∈ H(R)`. -/
theorem mem_range_transport (e : G ≅ G) (H : ClosedSubgroup G) (R : CommAlgCat.{u} k)
    (x : G.obj R) : x ∈ ((transport e H).ι.app R).hom.range ↔
      (e.inv.app R).hom x ∈ (H.ι.app R).hom.range := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (inv_hom_apply e R _).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change (e.hom.app R).hom ((H.ι.app R).hom y) = x
    rw [hy, hom_inv_apply]

end Transport

section TransportField

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

local notation "res" => CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K)

/-- The image of a Borel subgroup under an automorphism is a Borel subgroup. -/
theorem isBorel_transport (e : G ≅ G) {B : ClosedSubgroup G} (hB : B.IsBorel) :
    (transport e B).IsBorel := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  refine ⟨h1, h2, h3, fun H hs hc hsol hle R => ?_⟩
  have hmax := h4 (transport (Functor.isoWhiskerLeft res e.symm) H) hs hc hsol (fun R => by
    rintro _ ⟨b, rfl⟩
    exact (mem_range_transport _ H R _).mpr (hle R ⟨b, rfl⟩)) R
  rintro _ ⟨h, rfl⟩
  exact (mem_range_transport e B _ _).mpr (hmax ⟨h, rfl⟩)

/-- The image of a parabolic subgroup under an automorphism is parabolic. -/
theorem isParabolic_transport (e : G ≅ G) {P : ClosedSubgroup G} (hP : P.IsParabolic) :
    (transport e P).IsParabolic := by
  obtain ⟨hs, B, hB, hle⟩ := hP
  refine ⟨hs, transport (Functor.isoWhiskerLeft res e) B, isBorel_transport _ hB, fun R => ?_⟩
  rintro _ ⟨b, rfl⟩
  obtain ⟨p, hp⟩ := hle R ⟨b, rfl⟩
  exact ⟨p, congrArg (e.hom.app ((res).obj R)).hom hp⟩

/-- The image of `g ∈ G(K)` in `G(R)`. -/
def pointAt (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (g : G.obj (.of K K)) (R : CommAlgCat.{u} K) :
    G.obj R :=
  (G.map (CommAlgCat.ofHom (Algebra.ofId K R))).hom g

/-- `pointAt` is compatible with base change. -/
theorem map_pointAt (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (g : G.obj (.of K K))
    {R S : CommAlgCat.{u} K} (φ : R ⟶ S) : (G.map φ).hom (pointAt G g R) = pointAt G g S := by
  unfold pointAt
  rw [← GrpCat.comp_apply, ← G.map_comp]
  congr 3
  exact CommAlgCat.hom_ext (Subsingleton.elim _ _)

/-- The inner automorphism `Int(g) : x ↦ g x g⁻¹` of `G`, for `g ∈ G(K)`. -/
def conjIso (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (g : G.obj (.of K K)) : G ≅ G where
  hom :=
    { app R := GrpCat.ofHom (MulAut.conj (pointAt G g R)).toMonoidHom
      naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x => by
        change pointAt G g S * (G.map φ).hom x * (pointAt G g S)⁻¹ =
          (G.map φ).hom (pointAt G g R * x * (pointAt G g R)⁻¹)
        rw [map_mul, map_mul, map_inv, map_pointAt]) }
  inv :=
    { app R := GrpCat.ofHom (MulAut.conj (pointAt G g R)⁻¹).toMonoidHom
      naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x => by
        change (pointAt G g S)⁻¹ * (G.map φ).hom x * (pointAt G g S)⁻¹⁻¹ =
          (G.map φ).hom ((pointAt G g R)⁻¹ * x * (pointAt G g R)⁻¹⁻¹)
        simp only [map_mul, map_inv, map_pointAt]) }
  hom_inv_id := by
    ext R x
    change (pointAt G g R)⁻¹ * (pointAt G g R * x * (pointAt G g R)⁻¹) * (pointAt G g R)⁻¹⁻¹ = x
    group
  inv_hom_id := by
    ext R x
    change pointAt G g R * ((pointAt G g R)⁻¹ * x * (pointAt G g R)⁻¹⁻¹) * (pointAt G g R)⁻¹ = x
    group

end TransportField

section GL2

/-- The permutation matrix `w = [[0, 1], [1, 0]]` (`w = w⁻¹`). -/
def wMat (R : Type) [CommRing R] : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `w ∈ GL₂(𝔽₂)`. -/
def wPt : (GL2 (ZMod 2)).obj (.of (ZMod 2) (ZMod 2)) :=
  (glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (ZMod 2))).symm (wMat _)

/-- `glMatEquiv` is multiplicative on points of `GL₂`. -/
theorem glMat_mul (R : CommAlgCat.{0} (ZMod 2)) (x y : (GL2 (ZMod 2)).obj R) :
    glMatEquiv (ZMod 2) 2 R (x * y : (GL2 (ZMod 2)).obj R) =
      glMatEquiv (ZMod 2) 2 R x * glMatEquiv (ZMod 2) 2 R y :=
  map_mul _ x y

/-- `glMatEquiv` commutes with inverses on points of `GL₂`. -/
theorem glMat_inv (R : CommAlgCat.{0} (ZMod 2)) (x : (GL2 (ZMod 2)).obj R) :
    glMatEquiv (ZMod 2) 2 R (x⁻¹ : (GL2 (ZMod 2)).obj R) = (glMatEquiv (ZMod 2) 2 R x)⁻¹ :=
  map_inv _ x

/-- The matrix of `w` in `GL₂(R)` is `w`. -/
theorem glMatEquiv_pointAt_wPt (R : CommAlgCat.{0} (ZMod 2)) :
    glMatEquiv (ZMod 2) 2 R (pointAt (GL2 (ZMod 2)) wPt R) = wMat R := by
  refine (glMatEquiv_map (ZMod 2) 2 (R := CommAlgCat.of (ZMod 2) (ZMod 2)) (S := R)
    (Algebra.ofId _ R) wPt).trans ?_
  rw [wPt, MulEquiv.apply_symm_apply]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wMat]

/-- The matrix of `w⁻¹` in `GL₂(R)` is `w⁻¹`. -/
theorem glMatEquiv_pointAt_wPt_inv (R : CommAlgCat.{0} (ZMod 2)) :
    glMatEquiv (ZMod 2) 2 R ((pointAt (GL2 (ZMod 2)) wPt R)⁻¹ : (GL2 (ZMod 2)).obj R) =
      (wMat R)⁻¹ := by
  rw [glMat_inv, glMatEquiv_pointAt_wPt]

/-- The matrix of `w⁻¹⁻¹` in `GL₂(R)` is `w⁻¹⁻¹`. -/
theorem glMatEquiv_pointAt_wPt_inv_inv (R : CommAlgCat.{0} (ZMod 2)) :
    glMatEquiv (ZMod 2) 2 R ((pointAt (GL2 (ZMod 2)) wPt R)⁻¹⁻¹ : (GL2 (ZMod 2)).obj R) =
      (wMat R)⁻¹⁻¹ := by
  rw [glMat_inv, glMatEquiv_pointAt_wPt_inv]

/-- The matrix of `Int(w)(g)` is `w g w`. -/
theorem glMatEquiv_conj_hom (R : CommAlgCat.{0} (ZMod 2)) (g : (GL2 (ZMod 2)).obj R) :
    glMatEquiv (ZMod 2) 2 R (((conjIso (GL2 (ZMod 2)) wPt).hom.app R).hom g) =
      wMat R * glMatEquiv (ZMod 2) 2 R g * (wMat R)⁻¹ := by
  have e : ((conjIso (GL2 (ZMod 2)) wPt).hom.app R).hom g =
      pointAt _ wPt R * g * (pointAt _ wPt R)⁻¹ := rfl
  rw [e, glMat_mul, glMat_mul, glMatEquiv_pointAt_wPt, glMatEquiv_pointAt_wPt_inv]

/-- The matrix of `Int(w)⁻¹(g)` is `w g w`. -/
theorem glMatEquiv_conj_inv (R : CommAlgCat.{0} (ZMod 2)) (g : (GL2 (ZMod 2)).obj R) :
    glMatEquiv (ZMod 2) 2 R (((conjIso (GL2 (ZMod 2)) wPt).inv.app R).hom g) =
      (wMat R)⁻¹ * glMatEquiv (ZMod 2) 2 R g * (wMat R)⁻¹⁻¹ := by
  have e : ((conjIso (GL2 (ZMod 2)) wPt).inv.app R).hom g =
      (pointAt _ wPt R)⁻¹ * g * (pointAt _ wPt R)⁻¹⁻¹ := rfl
  rw [e, glMat_mul, glMat_mul, glMatEquiv_pointAt_wPt_inv, glMatEquiv_pointAt_wPt_inv_inv]

/-- The entries of `w M w`. -/
theorem wMat_conj_apply {R : Type} [CommRing R] (M : (Matrix (Fin 2) (Fin 2) R)ˣ) (i j : Fin 2) :
    ((wMat R * M * (wMat R)⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) i j =
      (M : Matrix (Fin 2) (Fin 2) R) (1 - i) (1 - j) := by
  fin_cases i <;> fin_cases j <;>
    simp [wMat, Matrix.mul_apply, Fin.sum_univ_two, Units.val_mul, Units.inv_mk, Matrix.vecMul,
      dotProduct]

/-- The entries of `w⁻¹ M w`. -/
theorem wMat_conj_inv_apply {R : Type} [CommRing R] (M : (Matrix (Fin 2) (Fin 2) R)ˣ)
    (i j : Fin 2) :
    (((wMat R)⁻¹ * M * (wMat R)⁻¹⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) :
      Matrix (Fin 2) (Fin 2) R) i j = (M : Matrix (Fin 2) (Fin 2) R) (1 - i) (1 - j) := by
  fin_cases i <;> fin_cases j <;>
    simp [wMat, Matrix.mul_apply, Fin.sum_univ_two, Units.val_mul, Units.inv_mk, Matrix.vecMul,
      dotProduct]

/-- The opposite Borel `B⁻ = wBw⁻¹ ⊆ GL₂` over `𝔽₂`, the lower triangular matrices. -/
def borelMinus : ClosedSubgroup (GL2 (ZMod 2)) :=
  transport (conjIso (GL2 (ZMod 2)) wPt) borel

/-- `g ∈ B(R)` iff its lower left entry is `0`. -/
theorem mem_range_borel_iff (R : CommAlgCat.{0} (ZMod 2)) (g : (GL2 (ZMod 2)).obj R) :
    g ∈ (borel.ι.app R).hom.range ↔
      ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
        Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    erw [glMatEquiv_ιB]
    exact z.2
  · intro h
    exact ⟨⟨glMatEquiv (ZMod 2) 2 R g, h⟩, (glMatEquiv (ZMod 2) 2 R).symm_apply_apply g⟩

/-- `g ∈ B⁻(R)` iff its upper right entry is `0`. -/
theorem mem_range_borelMinus_iff (R : CommAlgCat.{0} (ZMod 2)) (g : (GL2 (ZMod 2)).obj R) :
    g ∈ (borelMinus.ι.app R).hom.range ↔
      ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
        Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
  rw [borelMinus, mem_range_transport, mem_range_borel_iff, glMatEquiv_conj_inv,
    wMat_conj_inv_apply]
  rfl

/-- `g ∈ T(R)` iff both off-diagonal entries are `0`. -/
theorem mem_range_torus_iff_entries (R : CommAlgCat.{0} (ZMod 2)) (g : (GL2 (ZMod 2)).obj R) :
    g ∈ (torus.ι.app R).hom.range ↔
      ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
        Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
      ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
        Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    erw [glMatEquiv_ιT]
    simp [diagT, bmat]
  · rintro ⟨h10, h01⟩
    obtain ⟨ha, hd⟩ := isUnit_diag _ h10
    refine ⟨![ha.unit, hd.unit], (glMatEquiv (ZMod 2) 2 R).injective
      ((glMatEquiv_ιT (ZMod 2) R _).trans ?_)⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagT, bmat, h01, h10]

/-- `B ∩ B⁻ = T` on `R`-points. -/
theorem inf_borel_borelMinus (R : CommAlgCat.{0} (ZMod 2)) :
    (borel.ι.app R).hom.range ⊓ (borelMinus.ι.app R).hom.range = (torus.ι.app R).hom.range := by
  ext g
  rw [Subgroup.mem_inf, mem_range_borel_iff, mem_range_borelMinus_iff,
    mem_range_torus_iff_entries]

/-- `w` normalises `T`, so `T` has the same preimage in `B` under `B ↪ G` and
`B ≅ B⁻ ↪ G`. -/
theorem comap_torus_borelMinus (R : CommAlgCat.{0} (ZMod 2)) :
    (torus.ι.app R).hom.range.comap (borelMinus.ι.app R).hom =
      (torus.ι.app R).hom.range.comap (borel.ι.app R).hom := by
  ext z
  show (borelMinus.ι.app R).hom z ∈ (torus.ι.app R).hom.range ↔
    (borel.ι.app R).hom z ∈ (torus.ι.app R).hom.range
  rw [mem_range_torus_iff_entries, mem_range_torus_iff_entries]
  change (glMatEquiv (ZMod 2) 2 R (((conjIso (GL2 (ZMod 2)) wPt).hom.app R).hom
    ((borel.ι.app R).hom z)) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
    (glMatEquiv (ZMod 2) 2 R (((conjIso (GL2 (ZMod 2)) wPt).hom.app R).hom
    ((borel.ι.app R).hom z)) : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 ↔ _
  rw [glMatEquiv_conj_hom, wMat_conj_apply, wMat_conj_apply]
  exact and_comm

/-- The upper unitriangular `N⁻ = w N w⁻¹`, a smooth connected normal subgroup of `B⁻`
(`B⁻` is `B` as a group scheme). -/
def unipotentRadicalMinus : SmoothConnectedNormalSubgroup borelMinus.group :=
  unipotentRadical

end GL2

end NT.Witnesses.AlgebraicGeometry.Group.Reductive.ParabolicSubgroup

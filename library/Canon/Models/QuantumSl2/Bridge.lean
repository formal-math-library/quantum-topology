import Canon.Models.QuantumSl2.Basis
import Canon.RepresentationTheory.QuantumGroup.Forms
import Canon.Models.QuantumSl2.Transport


noncomputable section

open FreeAlgebra TensorProduct

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ}

namespace LibraryPresentation

abbrev lgen (q : kˣ) (g : QuantumGroup.Gen Unit) : QuantumGroup.Uqsl2 q :=
  QuantumGroup.UqAt.gen _ 1 q g

def toGen : Gen → QuantumGroup.Gen Unit
  | .E => .E ()
  | .F => .F ()
  | .K => .K ()
  | .Kinv => .Kinv ()

def ofGen : QuantumGroup.Gen Unit → Gen
  | .E _ => .E
  | .F _ => .F
  | .K _ => .K
  | .Kinv _ => .Kinv

theorem lgen_rel {x y : FreeAlgebra k (QuantumGroup.Gen Unit)}
    (h : QuantumGroup.UqAt.Rel (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q x y) :
    RingQuot.mkAlgHom k _ x = (RingQuot.mkAlgHom k _ y : QuantumGroup.Uqsl2 q) :=
  RingQuot.mkAlgHom_rel k h

theorem l_K_Kinv : lgen q (.K ()) * lgen q (.Kinv ()) = 1 := by
  simpa [lgen, QuantumGroup.UqAt.gen] using lgen_rel (q := q) (.K_Kinv ())

theorem l_Kinv_K : lgen q (.Kinv ()) * lgen q (.K ()) = 1 := by
  simpa [lgen, QuantumGroup.UqAt.gen] using lgen_rel (q := q) (.Kinv_K ())

theorem l_K_E :
    lgen q (.K ()) * lgen q (.E ()) = ((q ^ 2 : kˣ) : k) • (lgen q (.E ()) * lgen q (.K ())) := by
  simpa [lgen, QuantumGroup.UqAt.gen] using lgen_rel (q := q) (.K_E () ())

theorem l_K_F : lgen q (.K ()) * lgen q (.F ()) =
    ((q ^ (-2 : ℤ) : kˣ) : k) • (lgen q (.F ()) * lgen q (.K ())) := by
  simpa [lgen, QuantumGroup.UqAt.gen] using lgen_rel (q := q) (.K_F () ())

theorem l_E_F : ((q : k) - ((q⁻¹ : kˣ) : k)) •
    (lgen q (.E ()) * lgen q (.F ()) - lgen q (.F ()) * lgen q (.E ())) =
      lgen q (.K ()) - lgen q (.Kinv ()) := by
  simpa [lgen, QuantumGroup.UqAt.gen] using lgen_rel (q := q) (.E_F ())

end LibraryPresentation

open LibraryPresentation HopfTransport

variable (q) in
def toUqsl2 : U q →ₐ[k] QuantumGroup.Uqsl2 q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun g => lgen q (toGen g), by
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_smul, map_sub, map_one, FreeAlgebra.lift_ι_apply, toGen]
    · exact l_K_Kinv
    · exact l_Kinv_K
    · exact l_K_E
    · exact l_K_F
    · exact l_E_F⟩

variable (q) in
def ofUqsl2 : QuantumGroup.Uqsl2 q →ₐ[k] U q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun g => gen (ofGen g), by
    rintro _ _ (_ | _ | _ | _ | _ | _ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
    · simpa [ofGen] using K_mul_Kinv (q := q)
    · simpa [ofGen] using Kinv_mul_K (q := q)
    · simp
    · simpa [ofGen] using K_mul_E (q := q)
    · simpa [ofGen] using K_mul_F (q := q)
    · simpa [ofGen] using E_F_comm (q := q)
    all_goals exact absurd rfl h⟩

@[simp]
theorem toUqsl2_gen (g : Gen) : toUqsl2 q (gen g) = lgen q (toGen g) := by
  simp [toUqsl2]

@[simp]
theorem ofUqsl2_lgen (g : QuantumGroup.Gen Unit) : ofUqsl2 q (lgen q g) = gen (ofGen g) := by
  simp [ofUqsl2, lgen, QuantumGroup.UqAt.gen]

theorem LibraryPresentation.lalgHom_ext {A : Type*} [Semiring A] [Algebra k A]
    {f g : QuantumGroup.Uqsl2 q →ₐ[k] A} (h : ∀ x, f (lgen q x) = g (lgen q x)) : f = g :=
  RingQuot.ringQuot_ext' k f g (FreeAlgebra.hom_ext (funext h))

variable (q) in
def equivUqsl2 : U q ≃ₐ[k] QuantumGroup.Uqsl2 q :=
  AlgEquiv.ofAlgHom (toUqsl2 q) (ofUqsl2 q)
    (lalgHom_ext fun g => by cases g <;> simp [toGen, ofGen])
    (algHom_ext fun g => by cases g <;> simp [toGen, ofGen])

@[simp]
theorem equivUqsl2_gen (g : Gen) : equivUqsl2 q (gen g) = lgen q (toGen g) :=
  toUqsl2_gen g

@[simp]
theorem equivUqsl2_symm_lgen (g : QuantumGroup.Gen Unit) :
    (equivUqsl2 q).symm (lgen q g) = gen (ofGen g) :=
  ofUqsl2_lgen g


scoped instance hopfAlgebraUqsl2 : HopfAlgebra k (QuantumGroup.Uqsl2 q) :=
  transportHopfAlgebra (equivUqsl2 q)

variable (q) in
def bialgEquivUqsl2 : U q ≃ₐc[k] QuantumGroup.Uqsl2 q :=
  transportBialgEquiv (equivUqsl2 q)

@[simp]
theorem bialgEquivUqsl2_apply (x : U q) : bialgEquivUqsl2 q x = equivUqsl2 q x := rfl

theorem comul_equivUqsl2 (x : U q) : Coalgebra.comul (R := k) (equivUqsl2 q x) =
    TensorProduct.map (equivUqsl2 q).toLinearMap (equivUqsl2 q).toLinearMap
      (Coalgebra.comul (R := k) x) :=
  transport_comul_apply (equivUqsl2 q) x

theorem counit_equivUqsl2 (x : U q) :
    Coalgebra.counit (R := k) (equivUqsl2 q x) = Coalgebra.counit (R := k) x :=
  transport_counit_apply (equivUqsl2 q) x

theorem antipode_equivUqsl2 (x : U q) :
    HopfAlgebra.antipode k (equivUqsl2 q x) = equivUqsl2 q (HopfAlgebra.antipode k x) :=
  transport_antipode_apply (equivUqsl2 q) x

theorem lgen_toGen (g : Gen) : lgen q (toGen g) = equivUqsl2 q (gen g) :=
  (equivUqsl2_gen g).symm

theorem comul_lgen_E : Coalgebra.comul (R := k) (lgen q (.E ())) =
    lgen q (.E ()) ⊗ₜ lgen q (.K ()) + 1 ⊗ₜ lgen q (.E ()) := by
  rw [show (.E () : QuantumGroup.Gen Unit) = toGen .E from rfl, lgen_toGen, comul_equivUqsl2,
    comul_gen]
  simp [comulGen, toGen]

theorem comul_lgen_F : Coalgebra.comul (R := k) (lgen q (.F ())) =
    lgen q (.F ()) ⊗ₜ 1 + lgen q (.Kinv ()) ⊗ₜ lgen q (.F ()) := by
  rw [show (.F () : QuantumGroup.Gen Unit) = toGen .F from rfl, lgen_toGen, comul_equivUqsl2,
    comul_gen]
  simp [comulGen, toGen]

theorem comul_lgen_K : Coalgebra.comul (R := k) (lgen q (.K ())) =
    lgen q (.K ()) ⊗ₜ lgen q (.K ()) := by
  rw [show (.K () : QuantumGroup.Gen Unit) = toGen .K from rfl, lgen_toGen, comul_equivUqsl2,
    comul_gen]
  simp [comulGen, toGen]

theorem comul_lgen_Kinv : Coalgebra.comul (R := k) (lgen q (.Kinv ())) =
    lgen q (.Kinv ()) ⊗ₜ lgen q (.Kinv ()) := by
  rw [show (.Kinv () : QuantumGroup.Gen Unit) = toGen .Kinv from rfl, lgen_toGen,
    comul_equivUqsl2, comul_gen]
  simp [comulGen, toGen]

theorem counit_lgen (g : QuantumGroup.Gen Unit) :
    Coalgebra.counit (R := k) (lgen q g) = counitGen (ofGen g) := by
  have h := counit_equivUqsl2 ((equivUqsl2 q).symm (lgen q g))
  rwa [AlgEquiv.apply_symm_apply, equivUqsl2_symm_lgen, counit_gen] at h

theorem antipode_lgen_E : HopfAlgebra.antipode k (lgen q (.E ())) =
    -(lgen q (.E ()) * lgen q (.Kinv ())) := by
  rw [show (.E () : QuantumGroup.Gen Unit) = toGen .E from rfl, lgen_toGen, antipode_equivUqsl2,
    antipode_gen]
  simp [antipodeGen, toGen]

theorem antipode_lgen_F : HopfAlgebra.antipode k (lgen q (.F ())) =
    -(lgen q (.K ()) * lgen q (.F ())) := by
  rw [show (.F () : QuantumGroup.Gen Unit) = toGen .F from rfl, lgen_toGen, antipode_equivUqsl2,
    antipode_gen]
  simp [antipodeGen, toGen]

theorem antipode_lgen_K : HopfAlgebra.antipode k (lgen q (.K ())) = lgen q (.Kinv ()) := by
  rw [show (.K () : QuantumGroup.Gen Unit) = toGen .K from rfl, lgen_toGen, antipode_equivUqsl2,
    antipode_gen]
  simp [antipodeGen, toGen]

theorem antipode_lgen_Kinv : HopfAlgebra.antipode k (lgen q (.Kinv ())) = lgen q (.K ()) := by
  rw [show (.Kinv () : QuantumGroup.Gen Unit) = toGen .Kinv from rfl, lgen_toGen,
    antipode_equivUqsl2, antipode_gen]
  simp [antipodeGen, toGen]


variable (q) in
def lKunit : (QuantumGroup.Uqsl2 q)ˣ := ⟨lgen q (.K ()), lgen q (.Kinv ()), l_K_Kinv, l_Kinv_K⟩

theorem map_Kunit : Units.map (equivUqsl2 q : U q →* QuantumGroup.Uqsl2 q) Kunit = lKunit q :=
  Units.ext (by simp [Kunit, lKunit, toGen])

def pbwBasisUqsl2 (hq : (q : k) ^ 2 ≠ 1) :
    Module.Basis (ℕ × ℤ × ℕ) k (QuantumGroup.Uqsl2 q) :=
  (pbwBasis hq).map (equivUqsl2 q).toLinearEquiv

theorem pbwBasisUqsl2_apply (hq : (q : k) ^ 2 ≠ 1) (σ : ℕ × ℤ × ℕ) :
    pbwBasisUqsl2 hq σ =
      lgen q (.F ()) ^ σ.1 * ((lKunit q ^ σ.2.1 : (QuantumGroup.Uqsl2 q)ˣ) : _) *
        lgen q (.E ()) ^ σ.2.2 := by
  have hK : equivUqsl2 q ((Kunit ^ σ.2.1 : (U q)ˣ) : U q) = ((lKunit q ^ σ.2.1 : _ˣ) : _) := by
    rw [← map_Kunit, ← map_zpow]; rfl
  simp only [pbwBasisUqsl2, Module.Basis.map_apply, pbwBasis_apply, pbw,
    AlgEquiv.toLinearEquiv_apply, map_mul, map_pow, hK]
  simp [toGen]

end UqSl2

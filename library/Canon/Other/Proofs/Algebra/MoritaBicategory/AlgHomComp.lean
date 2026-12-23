import Canon.Other.Proofs.Algebra.MoritaBicategory.AlgHom

/-!
# Composites of the bimodules of algebra maps

The passage from algebra maps to bimodules respects identities and composition up to the
canonical isomorphisms `Alg2.ofAlgHomId` and `Alg2.ofAlgHomComp`.
-/

open CategoryTheory

namespace Canon.Alg2

universe u

variable {k : Type u} [CommRing k] {A B C : Alg2 k}

/-- The left action on the bimodule of an algebra map is multiplication. -/
@[simp] lemma lact_ofAlgHom (h : A →ₐ[k] B) (b x : B) :
    lact (ofAlgHom h) b x = (b * x : B) :=
  rfl

/-- The right action on the bimodule of an algebra map is multiplication through the map. -/
@[simp] lemma ract_ofAlgHom (h : A →ₐ[k] B) (x : B) (a : A) :
    ract (ofAlgHom h) x a = (x * h a : B) :=
  rfl

/-- The identity map of an algebra gives its identity bimodule. -/
noncomputable def ofAlgHomId : ofAlgHom (AlgHom.id k A) ≅ 𝟙 A :=
  isoMk (LinearEquiv.refl k A) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Multiplication through the second map, out of the composite of the bimodules of two algebra
maps. -/
noncomputable def ofAlgHomMul (h₁ : A →ₐ[k] B) (h₂ : B →ₐ[k] C) :
    space (ofAlgHom h₁ ≫ ofAlgHom h₂) →ₗ[k] C :=
  cdesc (f := ofAlgHom h₁) (g := ofAlgHom h₂) ((LinearMap.mul k C).compl₂ h₂.toLinearMap)
    (fun (n : C) b (m : B) => (mul_assoc n (h₂ b) (h₂ m)).trans
      (congrArg (fun y : C => n * y) (map_mul h₂ b m).symm))

/-- `ofAlgHomMul` multiplies the first factor of a pure tensor by the image of the second. -/
lemma ofAlgHomMul_cmk (h₁ : A →ₐ[k] B) (h₂ : B →ₐ[k] C) (n : C) (m : B) :
    ofAlgHomMul h₁ h₂ (cmk (ofAlgHom h₁) (ofAlgHom h₂) n m) = n * h₂ m :=
  cdesc_cmk (ofAlgHom h₁) (ofAlgHom h₂) _ _ n m

/-- The bimodule of a composite of algebra maps is the composite of their bimodules, by
`n ⊗ m ↦ n * h₂ m`; with `Alg2.ofAlgHomId` these identifications are coherent. -/
noncomputable def ofAlgHomComp (h₁ : A →ₐ[k] B) (h₂ : B →ₐ[k] C) :
    ofAlgHom h₁ ≫ ofAlgHom h₂ ≅ ofAlgHom (h₂.comp h₁) :=
  isoMk (M := ofAlgHom h₁ ≫ ofAlgHom h₂) (N := ofAlgHom (h₂.comp h₁))
    (LinearEquiv.ofLinearMap (ofAlgHomMul h₁ h₂)
      (LinearMap.flip (cmk (ofAlgHom h₁) (ofAlgHom h₂)) (1 : B))
      (LinearMap.ext fun (c : C) => (ofAlgHomMul_cmk h₁ h₂ c (1 : B)).trans
        ((congrArg (fun y : C => c * y) (map_one h₂)).trans (mul_one c)))
      (cmk_ext _ _ fun (n : C) (m : B) =>
        ((congrArg (fun z : C => cmk (ofAlgHom h₁) (ofAlgHom h₂) z (1 : B))
          (ofAlgHomMul_cmk h₁ h₂ n m)).trans
        (cmk_ract (ofAlgHom h₁) (ofAlgHom h₂) n m (1 : B))).trans
          (congrArg (cmk (ofAlgHom h₁) (ofAlgHom h₂) n) (mul_one m))))
    (comm_lact_of_cmk _ _ _ fun (c n : C) (m : B) =>
      (ofAlgHomMul_cmk h₁ h₂ (c * n) m).trans ((mul_assoc c n (h₂ m)).trans
        (congrArg (fun y : C => c * y) (ofAlgHomMul_cmk h₁ h₂ n m).symm)))
    (comm_ract_of_cmk _ _ _ fun (n : C) (m : B) (a : A) =>
      (ofAlgHomMul_cmk h₁ h₂ n (m * h₁ a)).trans
        (((congrArg (fun y : C => n * y) (map_mul h₂ m (h₁ a))).trans
          (mul_assoc n (h₂ m) _).symm).trans
          (congrArg (fun y : C => y * h₂ (h₁ a)) (ofAlgHomMul_cmk h₁ h₂ n m).symm)))

end Canon.Alg2

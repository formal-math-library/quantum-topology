/-
Coherence of the transfer of Morita contexts along identities and composites.
-/
import Canon.Morita.TransferComp

/-!
# Coherence of the transfer along identities and composites

The isomorphisms `(1_A)_*s ≅ s` and `(f ∘ g)_*s ≅ g_*(f_*s)` are natural, compatible with the
associativity and unit isomorphisms of the composition of Morita contexts, and compatible with
the conjugation of Morita contexts.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Context

open Bimodule

variable {k : Type u} [CommRing k] {A B C D : Alg2.{u} k}

/-- The isomorphism `(f ∘ g)_*s ≅ g_*(f_*s)` is natural in `f` and `g`. -/
@[reassoc]
theorem transferComp_naturality_left {f f' : Context A B} {g g' : Context B C} (α : f ⟶ f')
    (β : g ⟶ g') (s : Context A A.op) :
    transferMapLeft (compMap α β) s ≫ (transferComp f' g' s).hom =
      (transferComp f g s).hom ≫ transferMap g (transferMapLeft α s) ≫
        transferMapLeft β (transfer f' s) :=
  Hom.ext (Alg2.hom₂_ext_flip₂₃ fun _ _ _ _ _ => rfl) (Alg2.hom₂_ext_flip₃₂ fun _ _ _ _ _ => rfl)

/-- The isomorphism `(f ∘ g)_*s ≅ g_*(f_*s)` is natural in `s`. -/
@[reassoc]
theorem transferComp_naturality (f : Context A B) (g : Context B C) {s s' : Context A A.op}
    (p : s ⟶ s') :
    transferMap (f.comp g) p ≫ (transferComp f g s').hom =
      (transferComp f g s).hom ≫ transferMap g (transferMap f p) :=
  Hom.ext (Alg2.hom₂_ext_flip₂₃ fun _ _ _ _ _ => rfl) (Alg2.hom₂_ext_flip₃₂ fun _ _ _ _ _ => rfl)

/-- The morphisms of transferred contexts induced by a morphism `β : g ⟶ g'` of Morita contexts
commute with the transfers of a morphism `p : s ⟶ s'`. -/
@[reassoc]
theorem transferMapLeft_comp_transferMap {g g' : Context A B} (β : g ⟶ g') {s s' : Context A A.op}
    (p : s ⟶ s') :
    transferMapLeft β s ≫ transferMap g' p = transferMap g p ≫ transferMapLeft β s' :=
  Hom.ext (Alg2.hom₂_ext₃' fun _ _ _ => rfl) (Alg2.hom₂_ext₃ fun _ _ _ => rfl)

/-- The isomorphisms `(f ∘ g)_*s ≅ g_*(f_*s)` are compatible with the associativity isomorphism
of the composition of Morita contexts. -/
@[reassoc]
theorem transferComp_assoc (f : Context A B) (g : Context B C) (h : Context C D)
    (s : Context A A.op) :
    transferMapLeft (assoc f g h).hom s ≫ (transferComp f (g.comp h) s).hom ≫
        (transferComp g h (transfer f s)).hom =
      (transferComp (f.comp g) h s).hom ≫ transferMap h (transferComp f g s).hom :=
  Hom.ext (Alg2.hom₂_ext_flip₃₄ fun _ _ _ _ _ _ _ => rfl)
    (Alg2.hom₂_ext_flip₄₃ fun _ _ _ _ _ _ _ => rfl)

/-- The isomorphism `(1_A)_*s ≅ s` is natural in `s`. -/
@[reassoc]
theorem transferRefl_naturality {s s' : Context A A.op} (p : s ⟶ s') :
    transferMap (refl A) p ≫ (transferRefl s').hom = (transferRefl s).hom ≫ p :=
  Hom.ext
    (Alg2.hom₂_ext₃' fun (a₁ : A.carrier) (m : s.M.carrier) (a₂ : A.carrier) =>
      ((Alg2.map_rsmul p.f (op a₂) (s.M.str.lsmul (Alg2.opEquiv A a₁) m)).trans
        (congrArg (s'.M.str.rsmul (op a₂)) (Alg2.map_lsmul p.f (Alg2.opEquiv A a₁) m))).symm)
    (Alg2.hom₂_ext₃ fun (a₁ : A.carrier) (n : s.N.carrier) (a₂ : A.carrier) =>
      ((Alg2.map_lsmul p.g a₁ (s.N.str.rsmul (op (Alg2.opEquiv A a₂)) n)).trans
        (congrArg (s'.N.str.lsmul a₁) (Alg2.map_rsmul p.g (op (Alg2.opEquiv A a₂)) n))).symm)

/-- The isomorphism `(f ∘ 1_B)_*s ≅ (1_B)_*(f_*s) ≅ f_*s` is induced by the right unit
isomorphism `f ∘ 1_B ≅ f`. -/
theorem transferComp_refl_right (f : Context A B) (s : Context A A.op) :
    transferMapLeft (rightUnitor f).hom s =
      (transferComp f (refl B) s).hom ≫ (transferRefl (transfer f s)).hom :=
  Hom.ext
    (Alg2.hom₂_ext_flip₂₃ fun (n₁ : f.N.carrier) (b₁ : B.carrier) (m : s.M.carrier)
      (n₂ : f.N.carrier) (b₂ : B.carrier) => by
      show tmul (Alg2.flip f.N).str (s.M ≫ f.N).str (f.N.str.rsmul (op b₁) n₁)
          (tmul s.M.str f.N.str m (f.N.str.rsmul (op b₂) n₂)) =
        (transfer f s).M.str.rsmul (op b₂) ((transfer f s).M.str.lsmul (Alg2.opEquiv B b₁)
          (tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₁ (tmul s.M.str f.N.str m n₂)))
      rfl)
    (Alg2.hom₂_ext_flip₃₂ fun (b₁ : B.carrier) (m₁ : f.M.carrier) (n : s.N.carrier)
      (b₂ : B.carrier) (m₂ : f.M.carrier) => by
      show tmul (f.M ≫ s.N).str (Alg2.flip f.M).str
          (tmul f.M.str s.N.str (f.M.str.lsmul b₁ m₁) n) (f.M.str.lsmul b₂ m₂) =
        (transfer f s).N.str.lsmul b₁ ((transfer f s).N.str.rsmul (op (Alg2.opEquiv B b₂))
          (tmul (f.M ≫ s.N).str (Alg2.flip f.M).str (tmul f.M.str s.N.str m₁ n) m₂))
      rfl)

/-- The canonical isomorphism `f_*(s̄) ≅ (f_*s)‾` is natural in `s`. -/
@[reassoc]
theorem transferConj_naturality (f : Context A B) {s s' : Context A A.op} (p : s ⟶ s') :
    transferMap f (conjMap p) ≫ (transferConj f s').hom =
      (transferConj f s).hom ≫ conjMap (transferMap f p) :=
  Hom.ext
    (Alg2.hom₂_ext₃' fun (n₁ : f.N.carrier) (m : s.M.carrier) (n₂ : f.N.carrier) => by
      show tmul (Alg2.flip f.N).str (s'.M ≫ f.N).str n₂ (tmul s'.M.str f.N.str (p.f m) n₁) =
        tmul (Alg2.flip f.N).str (s'.M ≫ f.N).str n₂ (tmul s'.M.str f.N.str (p.f m) n₁)
      rfl)
    (Alg2.hom₂_ext₃ fun (m₁ : f.M.carrier) (n : s.N.carrier) (m₂ : f.M.carrier) => by
      show tmul (f.M ≫ s'.N).str (Alg2.flip f.M).str (tmul f.M.str s'.N.str m₂ (p.g n)) m₁ =
        tmul (f.M ≫ s'.N).str (Alg2.flip f.M).str (tmul f.M.str s'.N.str m₂ (p.g n)) m₁
      rfl)

/-- The isomorphisms `(f ∘ g)_*s ≅ g_*(f_*s)` are compatible with the conjugation of Morita
contexts. -/
@[reassoc]
theorem transferComp_conj (f : Context A B) (g : Context B C) (s : Context A A.op) :
    (transferComp f g s.conj).hom ≫ transferMap g (transferConj f s).hom ≫
        (transferConj g (transfer f s)).hom =
      (transferConj (f.comp g) s).hom ≫ conjMap (transferComp f g s).hom :=
  Hom.ext (Alg2.hom₂_ext_flip₂₃ fun _ _ _ _ _ => rfl) (Alg2.hom₂_ext_flip₃₂ fun _ _ _ _ _ => rfl)

/-- The isomorphism `(1_A ∘ f)_*s ≅ f_*((1_A)_*s) ≅ f_*s` is induced by the left unit isomorphism
`1_A ∘ f ≅ f`. -/
theorem transferComp_refl_left (f : Context A B) (s : Context A A.op) :
    transferMapLeft (leftUnitor f).hom s =
      (transferComp (refl A) f s).hom ≫ transferMap f (transferRefl s).hom :=
  Hom.ext
    (Alg2.hom₂_ext_flip₂₃ fun (a₁ : A.carrier) (n₁ : f.N.carrier) (m : s.M.carrier)
      (a₂ : A.carrier) (n₂ : f.N.carrier) => by
      show tmul (Alg2.flip f.N).str (s.M ≫ f.N).str
          ((Alg2.flip f.N).str.rsmul (op (Alg2.opEquiv A a₁)) n₁)
          (tmul s.M.str f.N.str m (f.N.str.lsmul a₂ n₂)) =
        tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₁ (tmul s.M.str f.N.str
          (s.M.str.rsmul (op a₂) (s.M.str.lsmul (Alg2.opEquiv A a₁) m)) n₂)
      exact (tmul_rsmul (s := (Alg2.flip f.N).str) (t := (s.M ≫ f.N).str) (Alg2.opEquiv A a₁) n₁
          (tmul s.M.str f.N.str m (f.N.str.lsmul a₂ n₂))).trans
        (congrArg (tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₁)
          (tmul_rsmul (s := s.M.str) (t := f.N.str) a₂
            (s.M.str.lsmul (Alg2.opEquiv A a₁) m) n₂).symm))
    (Alg2.hom₂_ext_flip₃₂ fun (m₁ : f.M.carrier) (a₁ : A.carrier) (n : s.N.carrier)
      (m₂ : f.M.carrier) (a₂ : A.carrier) => by
      show tmul (f.M ≫ s.N).str (Alg2.flip f.M).str
          (tmul f.M.str s.N.str (f.M.str.rsmul (op a₁) m₁) n)
          ((Alg2.flip f.M).str.lsmul (Alg2.opEquiv A a₂) m₂) =
        tmul (f.M ≫ s.N).str (Alg2.flip f.M).str (tmul f.M.str s.N.str m₁
          (s.N.str.lsmul a₁ (s.N.str.rsmul (op (Alg2.opEquiv A a₂)) n))) m₂
      exact (tmul_rsmul (s := (f.M ≫ s.N).str) (t := (Alg2.flip f.M).str) (Alg2.opEquiv A a₂)
          (tmul f.M.str s.N.str (f.M.str.rsmul (op a₁) m₁) n) m₂).symm.trans
        (congrArg (fun z => tmul (f.M ≫ s.N).str (Alg2.flip f.M).str z m₂)
          (tmul_rsmul (s := f.M.str) (t := s.N.str) a₁ m₁
            (s.N.str.rsmul (op (Alg2.opEquiv A a₂)) n))))

/-- The isomorphism `(1_A)_*s ≅ s` is compatible with the conjugation of Morita contexts. -/
theorem transferRefl_conj (s : Context A A.op) :
    (transferRefl s.conj).hom =
      (transferConj (refl A) s).hom ≫ conjMap (transferRefl s).hom :=
  Hom.ext
    (Alg2.hom₂_ext₃' fun (a₁ : A.carrier) (m : s.M.carrier) (a₂ : A.carrier) => by
      show s.M.str.lsmul (Alg2.opEquiv A a₂) (s.M.str.rsmul (op a₁) m) =
        s.M.str.rsmul (op a₁) (s.M.str.lsmul (Alg2.opEquiv A a₂) m)
      exact s.M.str.lsmul_rsmul _ _ _)
    (Alg2.hom₂_ext₃ fun (a₁ : A.carrier) (n : s.N.carrier) (a₂ : A.carrier) => by
      show s.N.str.rsmul (op (Alg2.opEquiv A a₁)) (s.N.str.lsmul a₂ n) =
        s.N.str.lsmul a₂ (s.N.str.rsmul (op (Alg2.opEquiv A a₁)) n)
      exact (s.N.str.lsmul_rsmul _ _ _).symm)

end Context

end Morita

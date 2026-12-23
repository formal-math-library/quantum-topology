/-
The transfer of a stellar structure along a Morita context.
-/
import Canon.Lemmas.Morita.ExtTriple
import Canon.Morita.ContextMap
import Canon.Morita.Sandwich
import Canon.Morita.Stellar

/-!
# The transfer of a stellar structure along a Morita context

Let `f` be a Morita context between algebras `A` and `B` over a commutative ring `k`, and `s` a
Morita context between `A` and its opposite algebra `Aᵒᵖ`.

## Main definitions

* `Morita.Context.transfer f s`: the Morita context `f̄ ∘ s ∘ f⁻¹` between `B` and `Bᵒᵖ`, where
  `f⁻¹` is the inverse of `f` and `f̄`, between `Aᵒᵖ` and `Bᵒᵖ`, is the inverse of its flip.
* `Morita.Context.transferMap f p`, `Morita.Context.transferIso f p`: the transfer of a morphism
  and of an isomorphism of Morita contexts between `A` and `Aᵒᵖ`.
* `Morita.Context.transferMapLeft α s`: the morphism of transferred contexts given by a
  morphism `α : f ⟶ f'` of Morita contexts between `A` and `B`.
* `Morita.Context.transferConj f s`: the canonical isomorphism from the transfer of the
  conjugate of `s` to the conjugate of the transfer of `s`.
* `Morita.Stellar.transfer S f`: the transfer `(f_*s, f_*σ)` of a stellar structure `S = (s, σ)`
  on `A` along `f`, a stellar structure on `B`.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Context

open Bimodule

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- The transfer `f̄ ∘ s ∘ f⁻¹` along a Morita context `f = (M, N, ε, η)` between `A` and `B` of
a Morita context `s = (M', N', ε', η')` between `A` and `Aᵒᵖ`: the composite of the inverse
`f⁻¹`, of `s` and of the inverse `f̄` of the flip of `f`, a Morita context between `B` and `Bᵒᵖ`
with bimodules `N̲ ⊗ (M' ⊗ N)` and `(M ⊗ N') ⊗ M̲`. -/
def transfer (f : Context A B) (s : Context A A.op) : Context B B.op :=
  (f.symm.comp s).comp f.flip.symm

/-- The pairing `η⁻¹` of a transferred Morita context on pure tensors. -/
theorem transfer_unit_inv_tmul (f : Context A B) (s : Context A A.op) (n₁ : f.N.carrier)
    (m : s.M.carrier) (n₂ : f.N.carrier) (m₁ : f.M.carrier) (n : s.N.carrier)
    (m₂ : f.M.carrier) :
    (transfer f s).unit.inv (tmul (transfer f s).M.str (transfer f s).N.str
        (tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₁ (tmul s.M.str f.N.str m n₂))
        (tmul (f.M ≫ s.N).str (Alg2.flip f.M).str (tmul f.M.str s.N.str m₁ n) m₂)) =
      Alg2.opEquiv B (f.unit.inv (tmul f.M.str f.N.str
        (f.M.str.rsmul (op ((Alg2.opEquiv A).symm (s.unit.inv (tmul s.M.str s.N.str m
          (s.N.str.lsmul (f.counit.hom (tmul f.N.str f.M.str n₂ m₁)) n))))) m₂) n₁)) := by
  rfl

/-- The pairing `ε` of a transferred Morita context on pure tensors. -/
theorem transfer_counit_tmul (f : Context A B) (s : Context A A.op) (m₁ : f.M.carrier)
    (n : s.N.carrier) (m₂ : f.M.carrier) (n₁ : f.N.carrier) (m : s.M.carrier)
    (n₂ : f.N.carrier) :
    (transfer f s).counit.hom (tmul (transfer f s).N.str (transfer f s).M.str
        (tmul (f.M ≫ s.N).str (Alg2.flip f.M).str (tmul f.M.str s.N.str m₁ n) m₂)
        (tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₁ (tmul s.M.str f.N.str m n₂))) =
      f.unit.inv (tmul f.M.str f.N.str m₁ (f.N.str.lsmul (s.counit.hom (tmul s.N.str s.M.str n
        (s.M.str.lsmul (Alg2.opEquiv A (f.counit.hom (tmul f.N.str f.M.str n₁ m₂))) m))) n₂)) := by
  rfl

/-- The transfer along `f` of a morphism `p : s ⟶ s'` of Morita contexts between `A` and
`Aᵒᵖ`: the composite of the identity of `f⁻¹`, of `p` and of the identity of `f̄`. -/
def transferMap (f : Context A B) {s s' : Context A A.op} (p : s ⟶ s') :
    transfer f s ⟶ transfer f s' :=
  compMap (compMap (𝟙 f.symm) p) (𝟙 f.flip.symm)

@[simp]
theorem transferMap_id (f : Context A B) (s : Context A A.op) :
    transferMap f (𝟙 s) = 𝟙 (transfer f s) := by
  rw [transferMap, compMap_id, compMap_id]
  rfl

theorem transferMap_comp (f : Context A B) {s s' s'' : Context A A.op} (p : s ⟶ s')
    (q : s' ⟶ s'') : transferMap f (p ≫ q) = transferMap f p ≫ transferMap f q := by
  have h₁ : compMap (𝟙 f.symm) (p ≫ q) = compMap (𝟙 f.symm) p ≫ compMap (𝟙 f.symm) q := by
    rw [← compMap_comp, Category.comp_id]
  have h₂ := compMap_comp (compMap (𝟙 f.symm) p) (compMap (𝟙 f.symm) q) (𝟙 f.flip.symm)
    (𝟙 f.flip.symm)
  rw [Category.comp_id] at h₂
  exact (congrArg (fun z => compMap z (𝟙 f.flip.symm)) h₁).trans h₂

/-- The transfer along `f` of an isomorphism of Morita contexts between `A` and `Aᵒᵖ`. -/
def transferIso (f : Context A B) {s s' : Context A A.op} (p : s ≅ s') :
    transfer f s ≅ transfer f s' where
  hom := transferMap f p.hom
  inv := transferMap f p.inv
  hom_inv_id := by rw [← transferMap_comp, Iso.hom_inv_id, transferMap_id]
  inv_hom_id := by rw [← transferMap_comp, Iso.inv_hom_id, transferMap_id]

/-- The morphism `α_* : f_*s ⟶ f'_*s` of transferred Morita contexts given by a morphism
`α : f ⟶ f'` of Morita contexts between `A` and `B`: the composite of the inverse of `α`, of
the identity of `s` and of the inverse of the flip of `α`. -/
def transferMapLeft {f f' : Context A B} (α : f ⟶ f') (s : Context A A.op) :
    transfer f s ⟶ transfer f' s :=
  compMap (compMap (symmMap α) (𝟙 s)) (symmMap (flipMap α))

@[simp]
theorem transferMapLeft_id (f : Context A B) (s : Context A A.op) :
    transferMapLeft (𝟙 f) s = 𝟙 (transfer f s) := by
  rw [transferMapLeft, flipMap_id, symmMap_id, symmMap_id, compMap_id, compMap_id]
  rfl

theorem transferMapLeft_comp {f f' f'' : Context A B} (α : f ⟶ f') (β : f' ⟶ f'')
    (s : Context A A.op) :
    transferMapLeft (α ≫ β) s = transferMapLeft α s ≫ transferMapLeft β s := by
  have h₁ : compMap (symmMap (α ≫ β)) (𝟙 s) =
      compMap (symmMap α) (𝟙 s) ≫ compMap (symmMap β) (𝟙 s) := by
    rw [← compMap_comp, Category.comp_id, symmMap_comp]
  have h₂ := compMap_comp (compMap (symmMap α) (𝟙 s)) (compMap (symmMap β) (𝟙 s))
    (symmMap (flipMap α)) (symmMap (flipMap β))
  rw [← symmMap_comp, ← flipMap_comp] at h₂
  exact (congrArg (fun z => compMap z (symmMap (flipMap (α ≫ β)))) h₁).trans h₂

theorem transferConj_unit_inv (f : Context A B) (s : Context A A.op) :
    (Alg2.conjOpSandwich f.N f.N s.M).hom ▷ (transfer f s.conj).N ≫
        (transfer f s).conj.M ◁ (Alg2.conjSandwich f.M f.M s.N).hom ≫
          (transfer f s).conj.unit.inv =
      (transfer f s.conj).unit.inv := by
  refine Alg2.hom₂_ext₃₃ fun (n₁ : f.N.carrier) (m : s.M.carrier) (n₂ : f.N.carrier)
    (m₁ : f.M.carrier) (n : s.N.carrier) (m₂ : f.M.carrier) => ?_
  show Alg2.opEquiv B ((transfer f s).counit.hom
      (tmul (transfer f s).N.str (transfer f s).M.str
        (tmul (f.M ≫ s.N).str (Alg2.flip f.M).str (tmul f.M.str s.N.str m₂ n) m₁)
        (tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₂ (tmul s.M.str f.N.str m n₁)))) =
    (transfer f s.conj).unit.inv (tmul (transfer f s.conj).M.str (transfer f s.conj).N.str
      (tmul (Alg2.flip f.N).str (s.conj.M ≫ f.N).str n₁ (tmul s.conj.M.str f.N.str m n₂))
      (tmul (f.M ≫ s.conj.N).str (Alg2.flip f.M).str (tmul f.M.str s.conj.N.str m₁ n) m₂))
  have e₁ := transfer_counit_tmul f s m₂ n m₁ n₂ m n₁
  have e₂ := transfer_unit_inv_tmul f s.conj n₁ m n₂ m₁ n m₂
  have h : (Alg2.opEquiv A).symm (s.conj.unit.inv (tmul s.conj.M.str s.conj.N.str m
      (s.conj.N.str.lsmul (f.counit.hom (tmul f.N.str f.M.str n₂ m₁)) n))) =
      s.counit.hom (tmul s.N.str s.M.str n
        (s.M.str.lsmul (Alg2.opEquiv A (f.counit.hom (tmul f.N.str f.M.str n₂ m₁))) m)) :=
    ((Alg2.opEquiv A).symm_apply_apply _).trans (congrArg s.counit.hom
      (tmul_rsmul (Alg2.opEquiv A (f.counit.hom (tmul f.N.str f.M.str n₂ m₁))) n m))
  refine (congrArg (Alg2.opEquiv B) e₁).trans (Eq.trans ?_ e₂.symm)
  refine congrArg (fun z => Alg2.opEquiv B (f.unit.inv z)) ?_
  refine Eq.trans ?_
    (congrArg (fun w : A.carrier => tmul f.M.str f.N.str (f.M.str.rsmul (op w) m₂) n₁) h.symm)
  exact (tmul_rsmul _ m₂ n₁).symm

theorem transferConj_counit (f : Context A B) (s : Context A A.op) :
    (Alg2.conjSandwich f.M f.M s.N).hom ▷ (transfer f s.conj).M ≫
        (transfer f s).conj.N ◁ (Alg2.conjOpSandwich f.N f.N s.M).hom ≫
          (transfer f s).conj.counit.hom =
      (transfer f s.conj).counit.hom := by
  refine Alg2.hom₂_ext₃₃' fun (m₁ : f.M.carrier) (n : s.N.carrier) (m₂ : f.M.carrier)
    (n₁ : f.N.carrier) (m : s.M.carrier) (n₂ : f.N.carrier) => ?_
  show (Alg2.opEquiv B).symm ((transfer f s).unit.inv
      (tmul (transfer f s).M.str (transfer f s).N.str
        (tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₂ (tmul s.M.str f.N.str m n₁))
        (tmul (f.M ≫ s.N).str (Alg2.flip f.M).str (tmul f.M.str s.N.str m₂ n) m₁))) =
    (transfer f s.conj).counit.hom (tmul (transfer f s.conj).N.str (transfer f s.conj).M.str
      (tmul (f.M ≫ s.conj.N).str (Alg2.flip f.M).str (tmul f.M.str s.conj.N.str m₁ n) m₂)
      (tmul (Alg2.flip f.N).str (s.conj.M ≫ f.N).str n₁ (tmul s.conj.M.str f.N.str m n₂)))
  have e₁ := transfer_unit_inv_tmul f s n₂ m n₁ m₂ n m₁
  have e₂ := transfer_counit_tmul f s.conj m₁ n m₂ n₁ m n₂
  have h : (s.conj.counit.hom (tmul s.conj.N.str s.conj.M.str n
      (s.conj.M.str.lsmul (Alg2.opEquiv A (f.counit.hom (tmul f.N.str f.M.str n₁ m₂))) m)) :
        A.carrier) =
      (Alg2.opEquiv A).symm (s.unit.inv (tmul s.M.str s.N.str m
        (s.N.str.lsmul (f.counit.hom (tmul f.N.str f.M.str n₁ m₂)) n))) :=
    congrArg (fun z => (Alg2.opEquiv A).symm (s.unit.inv z))
      (tmul_rsmul (s := s.M.str) (t := s.N.str) (f.counit.hom (tmul f.N.str f.M.str n₁ m₂)) m n)
  refine (congrArg (Alg2.opEquiv B).symm e₁).trans (Eq.trans ?_ e₂.symm)
  refine ((Alg2.opEquiv B).symm_apply_apply _).trans ?_
  refine congrArg f.unit.inv ?_
  refine (tmul_rsmul _ m₁ n₂).trans ?_
  exact congrArg (fun w : A.carrier => tmul f.M.str f.N.str m₁ (f.N.str.lsmul w n₂)) h.symm

/-- The canonical isomorphism `f_*(s̄) ≅ (f_*s)‾` from the transfer of the conjugate of a
Morita context `s` between `A` and `Aᵒᵖ` to the conjugate of its transfer: on the bimodules,
`n₁ ⊗ (m ⊗ n₂) ↦ n₂ ⊗ (m ⊗ n₁)` and `(m₁ ⊗ n) ⊗ m₂ ↦ (m₂ ⊗ n) ⊗ m₁`. -/
def transferConj (f : Context A B) (s : Context A A.op) :
    transfer f s.conj ≅ (transfer f s).conj :=
  isoMk (c := transfer f s.conj) (c' := (transfer f s).conj) (Alg2.conjOpSandwich f.N f.N s.M)
    (Alg2.conjSandwich f.M f.M s.N) (transferConj_unit_inv f s) (transferConj_counit f s)

@[simp]
theorem transferMap_f_tmul (f : Context A B) {s s' : Context A A.op} (p : s ⟶ s')
    (n₁ : f.N.carrier) (m : s.M.carrier) (n₂ : f.N.carrier) :
    (transferMap f p).f
        (tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₁ (tmul s.M.str f.N.str m n₂)) =
      tmul (Alg2.flip f.N).str (s'.M ≫ f.N).str n₁ (tmul s'.M.str f.N.str (p.f m) n₂) :=
  rfl

@[simp]
theorem transferMap_g_tmul (f : Context A B) {s s' : Context A A.op} (p : s ⟶ s')
    (m₁ : f.M.carrier) (n : s.N.carrier) (m₂ : f.M.carrier) :
    (transferMap f p).g
        (tmul (f.M ≫ s.N).str (Alg2.flip f.M).str (tmul f.M.str s.N.str m₁ n) m₂) =
      tmul (f.M ≫ s'.N).str (Alg2.flip f.M).str (tmul f.M.str s'.N.str m₁ (p.g n)) m₂ :=
  rfl

@[simp]
theorem transferMapLeft_f_tmul {f f' : Context A B} (α : f ⟶ f') (s : Context A A.op)
    (n₁ : f.N.carrier) (m : s.M.carrier) (n₂ : f.N.carrier) :
    (transferMapLeft α s).f
        (tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₁ (tmul s.M.str f.N.str m n₂)) =
      tmul (Alg2.flip f'.N).str (s.M ≫ f'.N).str (α.g n₁) (tmul s.M.str f'.N.str m (α.g n₂)) :=
  rfl

@[simp]
theorem transferMapLeft_g_tmul {f f' : Context A B} (α : f ⟶ f') (s : Context A A.op)
    (m₁ : f.M.carrier) (n : s.N.carrier) (m₂ : f.M.carrier) :
    (transferMapLeft α s).g
        (tmul (f.M ≫ s.N).str (Alg2.flip f.M).str (tmul f.M.str s.N.str m₁ n) m₂) =
      tmul (f'.M ≫ s.N).str (Alg2.flip f'.M).str (tmul f'.M.str s.N.str (α.f m₁) n) (α.f m₂) :=
  rfl

@[simp]
theorem transferConj_hom_f_tmul (f : Context A B) (s : Context A A.op) (n₁ : f.N.carrier)
    (m : s.M.carrier) (n₂ : f.N.carrier) :
    (transferConj f s).hom.f
        (tmul (Alg2.flip f.N).str (s.conj.M ≫ f.N).str n₁ (tmul s.conj.M.str f.N.str m n₂)) =
      tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₂ (tmul s.M.str f.N.str m n₁) :=
  rfl

@[simp]
theorem transferConj_hom_g_tmul (f : Context A B) (s : Context A A.op) (m₁ : f.M.carrier)
    (n : s.N.carrier) (m₂ : f.M.carrier) :
    (transferConj f s).hom.g
        (tmul (f.M ≫ s.conj.N).str (Alg2.flip f.M).str (tmul f.M.str s.conj.N.str m₁ n) m₂) =
      tmul (f.M ≫ s.N).str (Alg2.flip f.M).str (tmul f.M.str s.N.str m₂ n) m₁ :=
  rfl

end Context

namespace Stellar

open Bimodule

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- The map `σ` of a stellar structure on the bimodule `M` is an involution. -/
theorem σ_f_σ_f (S : Stellar A) (m : S.s.M.carrier) : S.σ.hom.f (S.σ.hom.f m) = m := by
  have h : S.σ.hom.f ≫ Alg2.conjOpMap S.σ.hom.f = (Alg2.conjOpConjOp S.s.M).hom :=
    ((Context.comp_f S.σ.hom (Context.conjMap S.σ.hom)).symm.trans
      (congrArg Context.Hom.f S.conj_comp)).trans (Context.conjConj_hom_f S.s)
  have h₁ := congrArg (fun q : S.s.M ⟶ Alg2.conjOp (Alg2.conjOp S.s.M) => q m) h
  exact ((Alg2.conjOpMap_apply S.σ.hom.f (S.σ.hom.f m)).symm.trans
    ((Alg2.comp₂_apply S.σ.hom.f (Alg2.conjOpMap S.σ.hom.f) m).symm.trans h₁)).trans
    (Alg2.conjOpConjOp_hom_apply S.s.M m)

/-- The map `σ` of a stellar structure on the bimodule `N` is an involution. -/
theorem σ_g_σ_g (S : Stellar A) (n : S.s.N.carrier) : S.σ.hom.g (S.σ.hom.g n) = n := by
  have h : S.σ.hom.g ≫ Alg2.conjMap S.σ.hom.g = (Alg2.conjConj S.s.N).hom :=
    ((Context.comp_g S.σ.hom (Context.conjMap S.σ.hom)).symm.trans
      (congrArg Context.Hom.g S.conj_comp)).trans (Context.conjConj_hom_g S.s)
  have h₁ := congrArg (fun q : S.s.N ⟶ Alg2.conj (Alg2.conj S.s.N) => q n) h
  exact ((Alg2.conjMap_apply S.σ.hom.g (S.σ.hom.g n)).symm.trans
    ((Alg2.comp₂_apply S.σ.hom.g (Alg2.conjMap S.σ.hom.g) n).symm.trans h₁)).trans
    (Alg2.conjConj_hom_apply S.s.N n)

/-- The transferred isomorphism `f_*σ`, composed with its conjugate, is the canonical
isomorphism of `f_*s` with its double conjugate. -/
theorem transfer_conj_comp (S : Stellar A) (f : Context A B) :
    (Context.transferIso f S.σ ≪≫ Context.transferConj f S.s).hom ≫
        Context.conjMap (Context.transferIso f S.σ ≪≫ Context.transferConj f S.s).hom =
      (Context.conjConj (Context.transfer f S.s)).hom := by
  refine Context.Hom.ext ?_ ?_
  · refine Alg2.hom₂_ext₃' fun (n₁ : f.N.carrier) (m : S.s.M.carrier) (n₂ : f.N.carrier) => ?_
    show tmul (Alg2.flip f.N).str (S.s.M ≫ f.N).str n₁
        (tmul S.s.M.str f.N.str (S.σ.hom.f (S.σ.hom.f m)) n₂) =
      tmul (Alg2.flip f.N).str (S.s.M ≫ f.N).str n₁ (tmul S.s.M.str f.N.str m n₂)
    rw [S.σ_f_σ_f]
  · refine Alg2.hom₂_ext₃ fun (m₁ : f.M.carrier) (n : S.s.N.carrier) (m₂ : f.M.carrier) => ?_
    show tmul (f.M ≫ S.s.N).str (Alg2.flip f.M).str
        (tmul f.M.str S.s.N.str m₁ (S.σ.hom.g (S.σ.hom.g n))) m₂ =
      tmul (f.M ≫ S.s.N).str (Alg2.flip f.M).str (tmul f.M.str S.s.N.str m₁ n) m₂
    rw [S.σ_g_σ_g]

/-- The *transfer* `f_*S = (f_*s, f_*σ)` of a stellar structure `S = (s, σ)` on a `k`-algebra
`A` along a Morita context `f` between `A` and a `k`-algebra `B`: the stellar structure on `B`
whose Morita context between `B` and `Bᵒᵖ` is the composite `f_*s = f̄ ∘ s ∘ f⁻¹`, where `f⁻¹` is
the inverse of `f` and `f̄`, a Morita context between `Aᵒᵖ` and `Bᵒᵖ`, is the inverse of the
flip of `f`, and whose isomorphism `f_*σ : f_*s ≅ (f_*s)‾` is the composite of
`f̄ ∘ σ ∘ f⁻¹ : f̄ ∘ s ∘ f⁻¹ ≅ f̄ ∘ s̄ ∘ f⁻¹` and the canonical isomorphism
`f̄ ∘ s̄ ∘ f⁻¹ ≅ (f̄ ∘ s ∘ f⁻¹)‾`, which exchanges the two outer tensor factors.

See more: schommer-pries-thesis-2d-extended-tqft p.272
See more: schommer-pries-thesis-2d-extended-tqft p.272 -/
def transfer (S : Stellar A) (f : Context A B) : Stellar B where
  s := Context.transfer f S.s
  σ := Context.transferIso f S.σ ≪≫ Context.transferConj f S.s
  conj_comp := transfer_conj_comp S f

end Stellar

end Morita

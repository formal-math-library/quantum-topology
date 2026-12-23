/-
Linear forms and the structure isomorphism of the target of a 1-morphism of stellar algebras.
-/
import Canon.Lemmas.Morita.Compatible
import Canon.Lemmas.Morita.Context
import Canon.Morita.StellarHom

/-!
# Invariant linear forms along 1-morphisms of stellar algebras

Let `(f, φ)` be a 1-morphism of stellar algebras from `(A, s_A, σ_A)` to `(B, s_B, σ_B)` whose
Morita context `f` is compatible with linear forms `l_A` on `A` and `l_B` on `B`. If `l_A` is
invariant under `σ_A`, in the sense `l_A (ε_A (σ_A n ⊗ m)) = l_A (ε_A (n ⊗ σ_A m))` for the
pairing `ε_A` of `s_A`, then `l_B` is invariant under `σ_B` in the same sense
(`Morita.Stellar.Hom.map_counit_σ`).
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

namespace Context

open Bimodule

/-- Two bilinear maps on `((X ⊗ Y) ⊗ Z) × (U ⊗ (V ⊗ W))` that agree on the pairs of pure
tensors are equal. -/
theorem bilin_ext₃₃ {A' B' C' D' E' F' G' H' : Alg2.{u} k} {X : A' ⟶ B'} {Y : B' ⟶ C'}
    {Z : C' ⟶ D'} {U : E' ⟶ F'} {V : F' ⟶ G'} {W : G' ⟶ H'} {R : Type*} [AddCommMonoid R]
    [Module k R] {Φ Ψ : ((X ≫ Y) ≫ Z).carrier →ₗ[k] (U ≫ V ≫ W).carrier →ₗ[k] R}
    (h : ∀ x y z u v w, Φ (tmul (X ≫ Y).str Z.str (tmul X.str Y.str x y) z)
        (tmul U.str (V ≫ W).str u (tmul V.str W.str v w)) =
      Ψ (tmul (X ≫ Y).str Z.str (tmul X.str Y.str x y) z)
        (tmul U.str (V ≫ W).str u (tmul V.str W.str v w))) : Φ = Ψ := by
  ext x y z u v w
  exact h x y z u v w

end Context

namespace Stellar

open Bimodule

/-- The structure isomorphism of a stellar structure on the bimodule `M` is semilinear:
`σ (x · m · y) = y · σ m · x`. -/
theorem σ_f_lsmul_rsmul (S : Stellar A) (x y : A.carrier) (m : S.s.M.carrier) :
    S.σ.hom.f (S.s.M.str.rsmul (op y) (S.s.M.str.lsmul (Alg2.opEquiv A x) m)) =
      S.s.M.str.lsmul (Alg2.opEquiv A y) (S.s.M.str.rsmul (op x) (S.σ.hom.f m)) :=
  (BimoduleCat.Hom.map_rsmul S.σ.hom.f (op y) _).trans
    (congrArg (S.s.M.str.lsmul (Alg2.opEquiv A y))
      (BimoduleCat.Hom.map_lsmul S.σ.hom.f (Alg2.opEquiv A x) m))

/-- For a 1-morphism `(f, φ)` of stellar algebras whose Morita context is compatible with linear
forms `l_A` and `l_B`, the value of `l_B` on the pairing `ε_B (φ ((m₁ ⊗ n) ⊗ m₂) ⊗ φ (n₁ ⊗ (m ⊗ n₂)))`
of `s_B` is `l_A (ε_A (n ⊗ ε (n₁ ⊗ m₂) · m) * ε (n₂ ⊗ m₁))`, in terms of the pairings `ε_A` of `s_A`
and `ε` of `f`. -/
theorem Hom.map_counit_tmul {S : Stellar A} {T : Stellar B} (F : Hom S T)
    {lA : A.carrier →ₗ[k] k} {lB : B.carrier →ₗ[k] k} (hF : F.f.IsCompatible lA lB)
    (m₁ : F.f.M.carrier) (n : S.s.N.carrier) (m₂ : F.f.M.carrier) (n₁ : F.f.N.carrier)
    (m : S.s.M.carrier) (n₂ : F.f.N.carrier) :
    lB (T.s.counit.hom (tmul T.s.N.str T.s.M.str
        (F.φ.hom.g (tmul (F.f.M ≫ S.s.N).str (Alg2.flip F.f.M).str
          (tmul F.f.M.str S.s.N.str m₁ n) m₂))
        (F.φ.hom.f (tmul (Alg2.flip F.f.N).str (S.s.M ≫ F.f.N).str n₁
          (tmul S.s.M.str F.f.N.str m n₂))))) =
      lA (S.s.pairA n (S.s.M.str.rsmul (op (F.f.pairA n₂ m₁))
        (S.s.M.str.lsmul (Alg2.opEquiv A (F.f.pairA n₁ m₂)) m))) := by
  refine (congrArg lB ((Context.Hom.counit_apply F.φ.hom _ _).trans
    (Context.transfer_counit_tmul F.f S.s m₁ n m₂ n₁ m n₂))).trans ?_
  rw [hF.pairing, Context.pairA_lsmul, ← Context.pairA_rsmul]

/-- Let `(f, φ)` be a 1-morphism of stellar algebras from `(A, s_A, σ_A)` to `(B, s_B, σ_B)`
whose Morita context `f` is compatible with linear forms `l_A` and `l_B`. If `l_A` is invariant
under the structure isomorphism `σ_A`, that is `l_A (ε_A (σ_A n ⊗ m)) = l_A (ε_A (n ⊗ σ_A m))`
for the pairing `ε_A` of `s_A`, then `l_B` is invariant under `σ_B` in the same sense. -/
theorem Hom.map_counit_σ {S : Stellar A} {T : Stellar B} (F : Hom S T)
    {lA : A.carrier →ₗ[k] k} {lB : B.carrier →ₗ[k] k} (hF : F.f.IsCompatible lA lB)
    (hS : ∀ (n : S.s.N.carrier) (m : S.s.M.carrier),
      lA (S.s.counit.hom (tmul S.s.N.str S.s.M.str (S.σ.hom.g n) m)) =
        lA (S.s.counit.hom (tmul S.s.N.str S.s.M.str n (S.σ.hom.f m))))
    (n : T.s.N.carrier) (m : T.s.M.carrier) :
    lB (T.s.counit.hom (tmul T.s.N.str T.s.M.str (T.σ.hom.g n) m)) =
      lB (T.s.counit.hom (tmul T.s.N.str T.s.M.str n (T.σ.hom.f m))) := by
  let φN : ((F.f.M ≫ S.s.N) ≫ Alg2.flip F.f.M).carrier →ₗ[k] T.s.N.carrier :=
    BimoduleCat.Hom.toLinearMap F.φ.hom.g
  let φM : (Alg2.flip F.f.N ≫ S.s.M ≫ F.f.N).carrier →ₗ[k] T.s.M.carrier :=
    BimoduleCat.Hom.toLinearMap F.φ.hom.f
  let σN : T.s.N.carrier →ₗ[k] T.s.N.carrier :=
    (BimoduleCat.Hom.toLinearMap T.σ.hom.g : T.s.N.carrier →ₗ[k] T.s.conj.N.carrier)
  let σM : T.s.M.carrier →ₗ[k] T.s.M.carrier :=
    (BimoduleCat.Hom.toLinearMap T.σ.hom.f : T.s.M.carrier →ₗ[k] T.s.conj.M.carrier)
  have key : ((tmul T.s.N.str T.s.M.str).compr₂
        (lB ∘ₗ BimoduleCat.Hom.toLinearMap T.s.counit.hom)).compl₁₂ (σN ∘ₗ φN) φM =
      ((tmul T.s.N.str T.s.M.str).compr₂
        (lB ∘ₗ BimoduleCat.Hom.toLinearMap T.s.counit.hom)).compl₁₂ φN (σM ∘ₗ φM) :=
    Context.bilin_ext₃₃ fun m₁ n' m₂ n₁ m' n₂ => by
      have hg : T.σ.hom.g (F.φ.hom.g (tmul (F.f.M ≫ S.s.N).str (Alg2.flip F.f.M).str
            (tmul F.f.M.str S.s.N.str m₁ n') m₂)) =
          F.φ.hom.g (tmul (F.f.M ≫ S.s.N).str (Alg2.flip F.f.M).str
            (tmul F.f.M.str S.s.N.str m₂ (S.σ.hom.g n')) m₁) :=
        congrArg (fun p : (S.transfer F.f).s ⟶ T.s.conj =>
          p.g (tmul (F.f.M ≫ S.s.N).str (Alg2.flip F.f.M).str
            (tmul F.f.M.str S.s.N.str m₁ n') m₂)) F.φ_comp_σ
      have hf : T.σ.hom.f (F.φ.hom.f (tmul (Alg2.flip F.f.N).str (S.s.M ≫ F.f.N).str n₁
            (tmul S.s.M.str F.f.N.str m' n₂))) =
          F.φ.hom.f (tmul (Alg2.flip F.f.N).str (S.s.M ≫ F.f.N).str n₂
            (tmul S.s.M.str F.f.N.str (S.σ.hom.f m') n₁)) :=
        congrArg (fun p : (S.transfer F.f).s ⟶ T.s.conj =>
          p.f (tmul (Alg2.flip F.f.N).str (S.s.M ≫ F.f.N).str n₁
            (tmul S.s.M.str F.f.N.str m' n₂))) F.φ_comp_σ
      simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.comp_apply]
      show lB (T.s.counit.hom (tmul T.s.N.str T.s.M.str
            (T.σ.hom.g (F.φ.hom.g (tmul (F.f.M ≫ S.s.N).str (Alg2.flip F.f.M).str
              (tmul F.f.M.str S.s.N.str m₁ n') m₂)))
            (F.φ.hom.f (tmul (Alg2.flip F.f.N).str (S.s.M ≫ F.f.N).str n₁
              (tmul S.s.M.str F.f.N.str m' n₂))))) =
          lB (T.s.counit.hom (tmul T.s.N.str T.s.M.str
            (F.φ.hom.g (tmul (F.f.M ≫ S.s.N).str (Alg2.flip F.f.M).str
              (tmul F.f.M.str S.s.N.str m₁ n') m₂))
            (T.σ.hom.f (F.φ.hom.f (tmul (Alg2.flip F.f.N).str (S.s.M ≫ F.f.N).str n₁
              (tmul S.s.M.str F.f.N.str m' n₂))))))
      rw [hg, hf]
      refine (F.map_counit_tmul hF m₂ (S.σ.hom.g n') m₁ n₁ m' n₂).trans
        (Eq.trans ?_ (F.map_counit_tmul hF m₁ n' m₂ n₂ (S.σ.hom.f m') n₁).symm)
      refine (hS n' _).trans (congrArg (fun z => lA (S.s.pairA n' z)) ?_)
      exact (S.σ_f_lsmul_rsmul (F.f.pairA n₁ m₁) (F.f.pairA n₂ m₂) m').trans
        (S.s.M.str.lsmul_rsmul _ _ _)
  have hn : F.φ.hom.g (F.φ.inv.g n) = n :=
    congrArg (fun p : T.s ⟶ T.s => p.g n) F.φ.inv_hom_id
  have hm : F.φ.hom.f (F.φ.inv.f m) = m :=
    congrArg (fun p : T.s ⟶ T.s => p.f m) F.φ.inv_hom_id
  have h := LinearMap.congr_fun₂ key (F.φ.inv.g n) (F.φ.inv.f m)
  have h' : lB (T.s.counit.hom (tmul T.s.N.str T.s.M.str
        (T.σ.hom.g (F.φ.hom.g (F.φ.inv.g n))) (F.φ.hom.f (F.φ.inv.f m)))) =
      lB (T.s.counit.hom (tmul T.s.N.str T.s.M.str (F.φ.hom.g (F.φ.inv.g n))
        (T.σ.hom.f (F.φ.hom.f (F.φ.inv.f m))))) := h
  rwa [hn, hm] at h'

end Stellar

end Morita

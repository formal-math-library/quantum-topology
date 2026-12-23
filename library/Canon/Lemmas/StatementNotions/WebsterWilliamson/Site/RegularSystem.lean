import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AdicConstant
import Canon.StatementNotions.WebsterWilliamson.WeilHypercohomology

/-!
# The regular Weil sheaf

The maps of a constant sheaf to a sheaf are given by constant functions. So the constant Weil sheaf
with values in the group ring of the Weil group represents the global sections over the algebraic
closure.

## Main definitions

* `WebsterWilliamson.Weil.regularSystem S F R`: the regular Weil sheaf.

## Main results

* `WebsterWilliamson.Weil.bijective_constantHom`: the maps of a constant sheaf to a sheaf.
* `WebsterWilliamson.Weil.bijective_map_regularSection`: the maps of the regular Weil sheaf to a
  Weil sheaf.
-/

open CategoryTheory Opposite

noncomputable section

/-- Sequences that an injective map shifts are equal, if their elements of index zero are. -/
theorem WebsterWilliamson.eq_of_apply_zero_eq {V : Type*} {φ : V → V} (hφ : Function.Injective φ)
    {x y : ℤ → V} (hx : ∀ n, φ (x n) = x (n + 1)) (hy : ∀ n, φ (y n) = y (n + 1)) (h : x 0 = y 0)
    (n : ℤ) : x n = y n := by
  induction n with
  | zero => exact h
  | succ n ih => rw [← hx, ← hy, ih]
  | pred n ih => exact hφ (by rw [hx, hy, sub_add_cancel, ih])

namespace WebsterWilliamson.Weil

open QuotientStack QuotientStack.LisseEtale

section Constant

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R] (M : ModuleCat.{0} R)

instance (J : GrothendieckTopology (LisseEtale S F)) :
    J.WEqualsLocallyBijective (ModuleCat.{0} R) :=
  .ofEssentiallySmall J

variable (S F) in
/-- Constant functions are locally constant. -/
def constantHom : (Functor.const _).obj M ⟶ constantPresheaf S F M where
  app _ := ModuleCat.ofHom (LocallyConstant.constₗ R)

instance : Presheaf.IsLocallyInjective (lisseEtaleTopology S F) (constantHom S F M) where
  equalizerSieve_mem {p} x y h P := by
    obtain rfl : x = y :=
      DFunLike.congr_fun (F := LocallyConstant (PrimeSpectrum p.unop.ring) M) h P
    exact ⟨_, 𝟙 _, rfl, .id, P, rfl⟩

instance : Presheaf.IsLocallySurjective (lisseEtaleTopology S F) (constantHom S F M) where
  imageSieve_mem {p} s P := by
    let s' : LocallyConstant (PrimeSpectrum p.ring) M := s
    obtain ⟨q, f, hf, hP, h⟩ := exists_isEtale_const s' P
    exact ⟨q, f, ⟨s' P, LocallyConstant.ext fun T ↦ (h T).symm⟩, hf, hP⟩

/-- The maps of a constant sheaf to a sheaf are those of the constant functions. -/
theorem bijective_constantHom (K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) :
    Function.Bijective fun f : (constantSheaf S F R).obj M ⟶ K ↦ constantHom S F M ≫ f.hom :=
  ((lisseEtaleTopology S F).W_of_isLocallyBijective (constantHom S F M) K.obj K.2).comp
    (fullyFaithfulSheafToPresheaf _ _).homEquiv.bijective

end Constant

/-- The translation of the functions on the powers of the Frobenius automorphism. -/
def translationAut (R : Type) [CommRing R] :
    Aut ((Functor.const ℕᵒᵖ).obj (ModuleCat.of R (ℤ →₀ R))) :=
  (Functor.const _).mapIso (Finsupp.domLCongr (Equiv.addRight (1 : ℤ))).toModuleIso

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

/-- The constant Weil sheaf with values in the functions on the powers of the Frobenius
automorphism. -/
abbrev regularSystem : WeilSystem S F R := constantSystem S F (translationAut R)

/-- The constant section of the regular Weil sheaf that belongs to a power of the Frobenius
automorphism. -/
def regularSection (n : ℤ) : (pushforward S F R).obj (regularSystem S F R) :=
  (⟨fun _ p ↦ LocallyConstant.const (PrimeSpectrum p.unop.ring) (Finsupp.single n (1 : R)),
    fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩ : globalSections (regularSystem S F R).obj.a)

theorem frobenius_regularSection (n : ℤ) :
    ((pushforward S F R).obj (regularSystem S F R)).ρ (.ofAdd 1) (regularSection S F R n) =
      regularSection S F R (n + 1) :=
  (globalSections.representation_generator _).trans (Subtype.ext (funext₂ fun _ p ↦
    LocallyConstant.ext (X := PrimeSpectrum p.unop.ring) fun _ ↦ Finsupp.domLCongr_single ..))

variable {S F R} {V : WeilSystem S F R}

theorem frobenius_map_regularSection (f : regularSystem S F R ⟶ V) (n : ℤ) :
    ((pushforward S F R).obj V).ρ (.ofAdd 1) ((pushforward S F R).map f (regularSection S F R n)) =
      (pushforward S F R).map f (regularSection S F R (n + 1)) := by
  rw [← frobenius_regularSection]
  exact congr($(((pushforward S F R).map f).hom.isIntertwining' (.ofAdd 1))
    (regularSection S F R n)).symm

variable (V) in
/-- The maps from the regular Weil sheaf are the global sections over the algebraic closure. -/
theorem bijective_map_regularSection : Function.Bijective fun f : regularSystem S F R ⟶ V ↦
    (pushforward S F R).map f (regularSection S F R 0) := by
  refine ⟨fun f g h ↦ ?_, fun s ↦ ?_⟩
  · have h' := eq_of_apply_zero_eq (((pushforward S F R).obj V).ρ.apply_bijective (.ofAdd 1)).1
      (frobenius_map_regularSection f) (frobenius_map_regularSection g) h
    exact ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun m ↦
      (bijective_constantHom _ _).1 (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
        (Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring congr(($(h' n)).1 m p)))))))
  let s' (n : ℤ) : globalSections V.obj.a := ((pushforward S F R).obj V).ρ (.ofAdd n) s
  have hs (n : ℤ) : globalSections.frobenius V (s' n) = s' (n + 1) := by
    refine (globalSections.representation_generator (s' n)).symm.trans ?_
    rw [add_comm]
    exact congr($(map_mul ((pushforward S F R).obj V).ρ (.ofAdd 1) (.ofAdd n)) s).symm
  have h₀ {W : Type} [AddCommGroup W] [Module R W] (v : ℤ → W) (n : ℤ) :
      Finsupp.linearCombination R v (Finsupp.single n 1) = v n :=
    (Finsupp.linearCombination_single ..).trans (one_smul _ _)
  let a (m : ℕᵒᵖ) : (Functor.const _).obj (.of R (ℤ →₀ R)) ⟶ (V.obj.a.obj m).obj :=
    { app p := ModuleCat.ofHom (Finsupp.linearCombination R fun n ↦ (s' n).1 m p)
      naturality p q f := ModuleCat.hom_ext (Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring <|
        (h₀ _ n).trans (((s' n).2.1 m f).symm.trans (congrArg ((V.obj.a.obj m).obj.map f)
          (h₀ (fun n ↦ (s' n).1 m p) n).symm))) }
  choose f hf using fun m ↦ (bijective_constantHom (.of R (ℤ →₀ R)) (V.obj.a.obj m)).2 (a m)
  have hf' (m : ℕᵒᵖ) (p : LisseEtale S F) (n : ℤ) : (f m).hom.app (op p)
      (LocallyConstant.const (PrimeSpectrum p.ring) (Finsupp.single n (1 : R))) =
        (s' n).1 m (op p) :=
    congr(($(hf m)).app (op p) (Finsupp.single n (1 : R))).trans (h₀ _ n)
  let g : regularSystem S F R ⟶ V := ObjectProperty.homMk
    { f := { app := f
             naturality m m' h := (bijective_constantHom _ _).1 <| NatTrans.ext <| funext fun p ↦
               ModuleCat.hom_ext <| Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring <|
                 (hf' m' p.unop n).trans (((s' n).2.2 h p).symm.trans
                   (congrArg ((V.obj.a.map h).hom.app p) (hf' m p.unop n).symm)) }
      h := NatTrans.ext (funext fun m ↦ by
        let i := (conjConstantSheaf (S := S) (R := R) (FiniteField.frobeniusAlgEquivOfAlgebraic k
          F).symm).symm.app (.of R (ℤ →₀ R))
        refine (cancel_epi i.hom).1 ((bijective_constantHom _ _).1 (NatTrans.ext (funext fun p ↦
          ModuleCat.hom_ext (Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_))))
        refine (congrArg ((V.obj.str.app m).hom.app p) (hf' m _ n)).trans
          (congr(($(hs n)).1 m p).trans ((hf' m p.unop (n + 1)).symm.trans ?_))
        exact congrArg ((f m).hom.app p) (LocallyConstant.ext (X := PrimeSpectrum p.unop.ring)
          fun _ ↦ (Finsupp.domLCongr_single (R := R) (Equiv.addRight (1 : ℤ)) n (1 : R)).symm)) }
  exact ⟨g, Subtype.ext (funext₂ fun m p ↦ (hf' m p.unop 0).trans
    congr(($(congr($(map_one ((pushforward S F R).obj V).ρ) s)).1 m p)))⟩

end WebsterWilliamson.Weil

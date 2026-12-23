import Canon.Lemmas.MainEquivalence.DegreeParts.PieceSums
import Canon.Lemmas.MainEquivalence.Quotients.PairsOverAffine
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.ColourQuotient

/-!
# Sheaves on geometric fibres of finite maps

The fibre of a finite map of affine schemes at a geometric point has finitely many points, and
sheaves on its de Rham prestack are families of sheaves at these points.

See more: [Stacks Project, Tag 00JB](https://stacks.math.columbia.edu/tag/00JB).

## Main results

* `SatakeTheory.MainEquivalence.exists_points_of_finite`: the points.
* `SatakeTheory.MainEquivalence.bijective_map_fibrePoints`: maps of sheaves.
-/

noncomputable section

universe u

open TensorProduct CategoryTheory DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd
  FiberProductPoint deRhamMap)
open DerivedGeometry.Prestack (sheafPullback)

namespace SatakeTheory.MainEquivalence

/-- **The points of a finite algebra over an algebraically closed field.** A map from it to a
reduced algebra is locally one of finitely many points. -/
theorem exists_points_of_finite {S R K : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [Module.Finite S R] [Field K] [IsAlgClosed K] [Algebra S K] :
    ∃ (n : ℕ) (ρ : Fin n ≃ (R →ₐ[S] K)), ∀ {A : Type u} [CommRing A] [Algebra S A] [Algebra K A]
      [IsScalarTower S K A] (α : R →ₐ[S] A), ∃ e : Fin n → A, CompleteOrthogonalIdempotents e ∧
        ∀ (l : Fin n) {B : Type u} [CommRing B] [IsReduced B] (g : A →+* B), g (e l) = 1 →
          ∀ r, g (α r) = g (algebraMap K A (ρ l r)) := by
  let D := K ⊗[S] R
  have : IsArtinianRing D := IsArtinianRing.of_finite K D
  let E := (Finite.equivFin (PrimeSpectrum D)).symm
  have hπ (P : PrimeSpectrum D) : ∃ π : D →ₐ[K] K, ∀ d, π d = 0 ↔ d ∈ P.asIdeal := by
    have := P.isPrime
    let i := AlgEquiv.ofBijective (Algebra.ofId K (D ⧸ P.asIdeal))
      (IsAlgClosed.algebraMap_bijective_of_isIntegral)
    refine ⟨i.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K P.asIdeal), fun d => ?_⟩
    simp [Ideal.Quotient.eq_zero_iff_mem]
  choose π hπ using hπ
  let ρ (i) : R →ₐ[S] K :=
    ((π (E i)).restrictScalars S).comp Algebra.TensorProduct.includeRight
  have hρ (σ : R →ₐ[S] K) : ∃ P : PrimeSpectrum D, ∀ r,
      π P (Algebra.TensorProduct.includeRight r) = σ r := by
    let τ : D →ₐ[K] K := Algebra.TensorProduct.lift (AlgHom.id K K) σ fun _ _ => .all _ _
    have hτ (r) : τ (Algebra.TensorProduct.includeRight r) = σ r :=
      (Algebra.TensorProduct.lift_tmul ..).trans (by simp)
    refine ⟨⟨RingHom.ker τ, RingHom.ker_isPrime τ⟩, fun r => ?_⟩
    have h : Algebra.TensorProduct.includeRight r - algebraMap K D (σ r) ∈ RingHom.ker τ := by
      rw [RingHom.mem_ker, map_sub, hτ, τ.commutes]
      exact sub_self _
    have := (hπ ⟨RingHom.ker τ, RingHom.ker_isPrime τ⟩ _).2 h
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at this
    exact this
  have hb : Function.Bijective ρ := by
    refine ⟨fun i j h => E.injective (PrimeSpectrum.ext (Ideal.ext fun d => ?_)), fun σ => ?_⟩
    · have : π (E i) = π (E j) := by
        ext r
        exact AlgHom.congr_fun h r
      rw [← hπ, ← hπ, this]
    · obtain ⟨P, hP⟩ := hρ σ
      obtain ⟨i, rfl⟩ := E.surjective P
      exact ⟨i, AlgHom.ext hP⟩
  refine ⟨_, .ofBijective ρ hb, fun {A} _ _ _ _ α => ?_⟩
  let δ : D →ₐ[K] A := Algebra.TensorProduct.lift (Algebra.ofId K A) α fun _ _ => .all _ _
  obtain ⟨e, he, hm⟩ := exists_idempotents_of_discreteTopology
    (PrimeSpectrum.continuous_comap δ.toRingHom) E
  refine ⟨e, he, fun l B _ _ g hg r => sub_eq_zero.1 ?_⟩
  have h₁ : α r - algebraMap K A (ρ l r) =
      δ (Algebra.TensorProduct.includeRight r - algebraMap K D (ρ l r)) := by
    rw [map_sub, δ.commutes]
    exact congrArg₂ _ ((Algebra.TensorProduct.lift_tmul ..).trans (by simp)).symm rfl
  have h₂ : Algebra.TensorProduct.includeRight r - algebraMap K D (ρ l r) ∈ (E l).asIdeal := by
    rw [← hπ, map_sub, AlgHom.commutes]
    exact sub_self _
  refine (map_sub g _ _).symm.trans ?_
  rw [Equiv.ofBijective_apply, h₁]
  refine (nilpotent_iff_mem_prime.2 fun P hP => ?_ : IsNilpotent _).eq_zero
  have h₃ := (hm l (PrimeSpectrum.comap g ⟨P, hP⟩)).1 fun h => hP.one_notMem (hg ▸ h)
  exact (PrimeSpectrum.ext_iff.1 h₃).ge h₂

/-- **The points of a finite map of affine schemes** over a geometric point. -/
theorem exists_points_of_finite_hom {k : Type u} [CommRing k] {K : Type u} [Field K] [IsAlgClosed K]
    [Algebra k K] {S R : CommAlgCat.{u} k} {f : S ⟶ R} (hf : f.hom.toRingHom.Finite)
    (g : S ⟶ CommAlgCat.of k K) :
    ∃ (n : ℕ) (ρ : Fin n ≃ {x : R ⟶ CommAlgCat.of k K // f ≫ x = g}), ∀ {A : CommAlgCat.{u} k}
      (α : R ⟶ A) (β : CommAlgCat.of k K ⟶ A), f ≫ α = g ≫ β →
        ∃ e : Fin n → A, CompleteOrthogonalIdempotents e ∧ ∀ (l : Fin n) {B : CommAlgCat.{u} k}
          (h : A ⟶ B), IsReduced B → h.hom (e l) = 1 → α ≫ h = (ρ l).1 ≫ β ≫ h := by
  let _ := f.hom.toRingHom.toAlgebra
  let _ := g.hom.toRingHom.toAlgebra
  have : Module.Finite S R := hf
  obtain ⟨n, ρ, hρ⟩ := exists_points_of_finite (S := S) (R := R) (K := K)
  have hf' : IsScalarTower k S R := .of_algebraMap_eq fun x => (f.hom.commutes x).symm
  have hg' : IsScalarTower k S K := .of_algebraMap_eq fun x => (g.hom.commutes x).symm
  let i : (R →ₐ[S] K) ≃ {x : R ⟶ CommAlgCat.of k K // f ≫ x = g} :=
    { toFun x := ⟨CommAlgCat.ofHom (x.restrictScalars k), by
        ext s
        exact x.commutes s⟩
      invFun x := { __ := x.1.hom, commutes' s := congrArg (fun y => y.hom s) x.2 }
      left_inv _ := rfl
      right_inv _ := rfl }
  refine ⟨n, ρ.trans i, fun {A} α β h => ?_⟩
  let _ := β.hom.toRingHom.toAlgebra
  let _ := (g ≫ β).hom.toRingHom.toAlgebra
  have : IsScalarTower S K A := .of_algebraMap_eq fun _ => rfl
  obtain ⟨e, he, h'⟩ := hρ (A := A)
    { __ := α.hom, commutes' s := congrArg (fun y => y.hom s) h }
  refine ⟨e, he, fun l B b _ hb => ?_⟩
  ext r
  exact h' l b.hom.toRingHom hb r

/-- Families of images determine maps between isomorphic objects. -/
theorem bijective_map_family_of_iso {I C : Type*} [Category* C] {D : I → Type*}
    [∀ i, Category* (D i)] {Q : ∀ i, C ⥤ D i} {M M' N N' : C} (e : M' ≅ M) (e' : N' ≅ N)
    (h : Function.Bijective fun (f : M' ⟶ N') i => (Q i).map f) :
    Function.Bijective fun (f : M ⟶ N) i => (Q i).map f := by
  refine (congrArg Function.Bijective (funext fun f => funext fun i => ?_)).mpr
    (((Equiv.piCongrRight fun i => ((Q i).mapIso e).homCongr ((Q i).mapIso e')).bijective.comp
      h).comp (e.symm.homCongr e'.symm).bijective)
  simp [← Functor.map_comp]

variable {k : Type u} [Field k] [CharZero k]

/-- **Sheaves on a prestack covered by disjoint pieces**: maps are determined by their restrictions
to the pieces. -/
theorem bijective_map_colourPullback_pieces {I : Type} {P X : ClassicalPrestack k}
    (F : I → (P.toBasedCategory ⥤ᵇ X.toBasedCategory))
    (hF : (Functor.pi' fun i => sheafPullback (deRhamMap (F i))).IsEquivalence)
    (M N : sheafColours X.deRham) :
    Function.Bijective fun (f : M ⟶ N) i => (colourPullback (deRhamMap (F i))).map f := by
  have := isEquivalence_toSheafColours X.deRham
  have h := fun x y => bijective_map_pi
    (fun i => sheafPullback_comp_toSheafColours (deRhamMap (F i))) hF
    (isEquivalence_toSheafColours _) x y
  refine bijective_map_family_of_iso ((toSheafColours _).objObjPreimageIso M)
    ((toSheafColours _).objObjPreimageIso N) ?_
  exact (Function.Bijective.of_comp_iff _
    (Functor.FullyFaithful.ofFullyFaithful (toSheafColours X.deRham)).homEquiv.bijective).1
      (h _ _)

/-- **Sheaves on the fibre of a finite map at a geometric point** are families of sheaves at its
points. -/
theorem bijective_map_fibrePoints {S R : CommAlgCat.{u} k} {K : Type u} [Field K] [IsAlgClosed K]
    [Algebra k K] {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    (hφ : (affineMap φ).hom.toRingHom.Finite)
    (q : (affineBase (.of k K)).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory)
    (M N : sheafColours (fiberProduct φ q).deRham) :
    Function.Bijective fun (f : M ⟶ N)
      (x : {x : (affineBase (.of k K)).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory //
        x.comp φ = q}) =>
          (colourPullback (deRhamMap (pairOfEq (B := BasedFunctor.id _) x.2))).map f := by
  let P := fiberProduct φ q
  let u := fiberProductFst φ q
  let v := fiberProductSnd φ q
  obtain ⟨n, ρ, hρ⟩ := exists_points_of_finite_hom hφ (affineMap q)
  let E := {x : (affineBase (.of k K)).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory //
        x.comp φ = q}
  have hE (x : E) : affineMap φ ≫ affineMap x.1 = affineMap q :=
    (fromBase_comp_affine x.1 φ _).symm.trans (congrArg affineMap x.2)
  let ε : E ≃ Fin n := Equiv.ofBijective (fun x => ρ.symm ⟨affineMap x.1, hE x⟩)
    ⟨fun x y h => Subtype.ext (affineMap_injective (congrArg Subtype.val (ρ.symm.injective h))),
      fun l => by
        obtain ⟨x, hx⟩ := exists_affineMap_eq (ρ l).1
        refine ⟨⟨x, affineMap_injective ?_⟩, ρ.symm_apply_eq.2 (Subtype.ext hx)⟩
        exact (fromBase_comp_affine x φ _).trans ((congrArg (_ ≫ ·) hx).trans (ρ l).2)⟩
  have hε (l) : affineMap (ε.symm l).1 = (ρ l).1 := by
    have := ρ.symm_apply_eq.1 (ε.apply_symm_apply l)
    exact congrArg Subtype.val this
  let F (l : Fin n) := pairOfEq (B := BasedFunctor.id _) (ε.symm l).2
  have hF (l z) : fromBase u ((F l).obj z) = (ρ l).1 ≫ fromBase v ((F l).obj z) := by
    have h₁ := fromBase_comp (F l) u z
    have h₂ := fromBase_comp (F l) v z
    have h₃ := fromBase_comp_affine (BasedFunctor.id _) (ε.symm l).1 z
    rw [hε] at h₃
    refine (cancel_mono (eqToHom ((F l).w_obj z))).1 (h₁.symm.trans (h₃.trans ?_))
    exact (congrArg ((ρ l).1 ≫ ·) h₂).trans (Category.assoc _ _ _).symm
  refine (Function.Bijective.of_comp_iff' (Equiv.piCongrLeft' _ ε).bijective _).1
    (bijective_map_colourPullback_pieces F (Tori.isEquivalence_pi'_sheafPullback F ?_ ?_ ?_) M N)
  · exact fun l z z' _ _ => ⟨fun m m' h => congrArg FiberProductPoint.Hom.snd h, fun m =>
      ⟨m.snd, FiberProductPoint.Hom.ext (hom_ext_affineBase
        (isHomLift_map (ε.symm l).1 (FiberProductPoint.isHomLift_snd m)) (IsHomLift.map _ m.fst))
          rfl⟩⟩
  · intro i j z z' _ hz ⟨m⟩
    have : Nontrivial (P.p.obj ((F j).obj z')) := (F j).w_obj z' ▸ hz
    have h := (fromBase_comp_map u m).symm.trans (congrArg (· ≫ P.p.map m) (hF i z))
    rw [hF, Category.assoc, fromBase_comp_map v m] at h
    refine ρ.injective (Subtype.ext (CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)))
    exact (fromBase v ((F j).obj z')).hom.toRingHom.injective
      (congrArg (fun g => g.hom r) h).symm
  · intro a ha
    obtain ⟨e, he, he'⟩ := hρ (fromBase u a) (fromBase v a)
      ((fromBase_comp_affine u φ a).symm.trans
        ((congrArg (fromBase · a) (fiberProduct_condition φ q)).trans (fromBase_comp_affine v q a)))
    refine ⟨n, e, he, fun l b m hb hl => ⟨l, v.obj b, ?_⟩⟩
    have h := he' l (P.p.map m) hb hl
    rw [fromBase_comp_map, fromBase_comp_map, ← hε, ← fromBase_comp_affine] at h
    refine ⟨eqToHom (fiberProductPoint_ext_affine ?_ rfl)⟩
    exact (obj_eq_fromBase (v.comp (ε.symm l).1) b).trans
      ((congrArg (Sigma.mk _) h.symm).trans (obj_eq_fromBase u b).symm)

end SatakeTheory.MainEquivalence

end

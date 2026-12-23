/-
The universal property of the Deligne–Kelly product under isomorphism of the functor of two
variables, and detection of transformations on the objects `m ⊠ n`.
-/
import Canon.PrTensor.DeligneKelly

/-!
# Deligne–Kelly products: isomorphic functors and detection on the objects `m ⊠ n`

A cocontinuous linear functor out of a Deligne–Kelly product `P` of `M` and `N` is determined
by its composite with the universal functor `M × N → P`, and so are the natural
transformations between two such functors.

* `PrTensor.IsCocontinuousBilinear.of_iso`, `PrTensor.IsDeligneKellyProduct.of_iso`: a functor
  of two variables isomorphic to a cocontinuous bilinear one, or to a universal one, is
  cocontinuous bilinear, or universal.
* `PrTensor.IsDeligneKellyProduct.natTrans_ext`: two natural transformations between
  cocontinuous linear functors are equal when their components at the objects `m ⊠ n` are.
* `PrTensor.IsDeligneKellyProduct.isIso_of_isIso_app`: a natural transformation between
  cocontinuous linear functors is an isomorphism when its components at the objects `m ⊠ n`
  are.
* `PrTensor.IsDeligneKellyProduct.exists_natTrans_app`: morphisms between the values of two
  cocontinuous linear functors at the objects `m ⊠ n`, natural in `m` and `n`, are the
  components of a natural transformation.
* `PrTensor.IsDeligneKellyProduct.exists_iso_app`,
  `PrTensor.IsDeligneKellyProduct.nonempty_iso`: two cocontinuous linear functors are
  isomorphic when their values at the objects `m ⊠ n` are, naturally in `m` and `n`, by an
  isomorphism with the given components.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits

universe u

variable {k : Type u} [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- A functor isomorphic to a cocontinuous linear functor is cocontinuous linear. -/
theorem IsCocontinuousLinear.of_iso {F G : M ⥤ N} (e : F ≅ G)
    (h : IsCocontinuousLinear k F) : IsCocontinuousLinear k G := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩

/-- A functor of two variables isomorphic to a cocontinuous bilinear functor is cocontinuous
bilinear. -/
theorem IsCocontinuousBilinear.of_iso {T T' : M ⥤ N ⥤ P} (e : T ≅ T')
    (h : IsCocontinuousBilinear k T) : IsCocontinuousBilinear k T' :=
  ⟨fun m => (h.1 m).of_iso (e.app m),
    fun n => (h.2 n).of_iso (((flipFunctor M N P).mapIso e).app n)⟩

/-- Isomorphic cocontinuous bilinear functors have isomorphic postcomposition functors. -/
def postcompBilinearIsoOfIso {T T' : M ⥤ N ⥤ P} (e : T ≅ T') (hT : IsCocontinuousBilinear k T)
    (hT' : IsCocontinuousBilinear k T') (L : Type (u + 1)) [Category.{u} L] [Preadditive L]
    [Linear k L] : postcompBilinear k L T hT ≅ postcompBilinear k L T' hT' :=
  NatIso.ofComponents
    (fun H => ObjectProperty.isoMk _
      (Functor.isoWhiskerRight e ((Functor.whiskeringRight N P L).obj H.obj)))
    fun {H H'} θ => by
      apply ObjectProperty.hom_ext
      ext m n
      exact (θ.hom.naturality ((e.hom.app m).app n)).symm

namespace IsDeligneKellyProduct

/-- The universal property of the Deligne–Kelly product is invariant under natural
isomorphism of the functor of two variables. -/
theorem of_iso {T T' : M ⥤ N ⥤ P} (e : T ≅ T') (h : IsDeligneKellyProduct k T) :
    IsDeligneKellyProduct k T' where
  isLocallyPresentable := h.isLocallyPresentable
  isCocontinuousBilinear := h.isCocontinuousBilinear.of_iso e
  isEquivalence L _ _ _ _ := by
    have := h.isEquivalence L
    exact Functor.isEquivalence_of_iso
      (postcompBilinearIsoOfIso e h.isCocontinuousBilinear (h.isCocontinuousBilinear.of_iso e) L)

variable [IsLocallyPresentable.{u} L]

/-- Two natural transformations between cocontinuous linear functors out of a Deligne–Kelly
product are equal as soon as their components at the objects `m ⊠ n` are. -/
theorem natTrans_ext {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T) {H H' : P ⥤ L}
    (hH : IsCocontinuousLinear k H) (hH' : IsCocontinuousLinear k H') {γ γ' : H ⟶ H'}
    (h : ∀ (m : M) (n : N), γ.app ((T.obj m).obj n) = γ'.app ((T.obj m).obj n)) : γ = γ' := by
  have hE := hT.isEquivalence L
  let X : (cocontinuousLinear k P L).FullSubcategory := ⟨H, hH⟩
  let X' : (cocontinuousLinear k P L).FullSubcategory := ⟨H', hH'⟩
  let δ : X ⟶ X' := ObjectProperty.homMk γ
  let δ' : X ⟶ X' := ObjectProperty.homMk γ'
  have h1 : (postcompBilinear k L T hT.isCocontinuousBilinear).map δ =
      (postcompBilinear k L T hT.isCocontinuousBilinear).map δ' := by
    apply ObjectProperty.hom_ext
    ext m n
    exact h m n
  have h2 : δ = δ' := (postcompBilinear k L T hT.isCocontinuousBilinear).map_injective h1
  exact congrArg (fun t : X ⟶ X' => t.hom) h2

/-- A natural transformation between cocontinuous linear functors out of a Deligne–Kelly
product is an isomorphism as soon as its components at the objects `m ⊠ n` are. -/
theorem isIso_of_isIso_app {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T) {H H' : P ⥤ L}
    (hH : IsCocontinuousLinear k H) (hH' : IsCocontinuousLinear k H') (γ : H ⟶ H')
    (h : ∀ (m : M) (n : N), IsIso (γ.app ((T.obj m).obj n))) : IsIso γ := by
  have hE := hT.isEquivalence L
  let X : (cocontinuousLinear k P L).FullSubcategory := ⟨H, hH⟩
  let X' : (cocontinuousLinear k P L).FullSubcategory := ⟨H', hH'⟩
  let γ' : X ⟶ X' := ObjectProperty.homMk γ
  have h1 : IsIso ((ObjectProperty.ι _).map
      ((postcompBilinear k L T hT.isCocontinuousBilinear).map γ')) := by
    have : ∀ m : M, IsIso (((ObjectProperty.ι _).map
        ((postcompBilinear k L T hT.isCocontinuousBilinear).map γ')).app m) := fun m => by
      have : ∀ n : N, IsIso ((((ObjectProperty.ι _).map
          ((postcompBilinear k L T hT.isCocontinuousBilinear).map γ')).app m).app n) :=
        fun n => h m n
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  have h2 : IsIso ((postcompBilinear k L T hT.isCocontinuousBilinear).map γ') :=
    isIso_of_fully_faithful (ObjectProperty.ι _) _
  have h3 : IsIso γ' :=
    isIso_of_fully_faithful (postcompBilinear k L T hT.isCocontinuousBilinear) γ'
  exact (ObjectProperty.ι _).map_isIso γ'

/-- Morphisms between the values of two cocontinuous linear functors out of a Deligne–Kelly
product at the objects `m ⊠ n`, natural in `m` and `n`, are the components of a natural
transformation of the two functors. -/
theorem exists_natTrans_app {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T) {H H' : P ⥤ L}
    (hH : IsCocontinuousLinear k H) (hH' : IsCocontinuousLinear k H')
    (θ : ∀ (m : M) (n : N), H.obj ((T.obj m).obj n) ⟶ H'.obj ((T.obj m).obj n))
    (hθ : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      H.map ((T.map f).app n ≫ (T.obj m').map g) ≫ θ m' n' =
        θ m n ≫ H'.map ((T.map f).app n ≫ (T.obj m').map g)) :
    ∃ γ : H ⟶ H', ∀ (m : M) (n : N), γ.app ((T.obj m).obj n) = θ m n := by
  have hE := hT.isEquivalence L
  let X : (cocontinuousLinear k P L).FullSubcategory := ⟨H, hH⟩
  let X' : (cocontinuousLinear k P L).FullSubcategory := ⟨H', hH'⟩
  have hθ₁ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      H.map ((T.obj m).map g) ≫ θ m n' = θ m n ≫ H'.map ((T.obj m).map g) := by
    intro m n n' g
    simpa using hθ (𝟙 m) g
  have hθ₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      H.map ((T.map f).app n) ≫ θ m' n = θ m n ≫ H'.map ((T.map f).app n) := by
    intro m m' f n
    simpa using hθ f (𝟙 n)
  let τ : (postcompBilinear k L T hT.isCocontinuousBilinear).obj X ⟶
      (postcompBilinear k L T hT.isCocontinuousBilinear).obj X' :=
    ObjectProperty.homMk
      { app := fun m => { app := fun n => θ m n, naturality := fun {n n'} g => hθ₁ m g }
        naturality := fun {m m'} f => NatTrans.ext (funext fun n => hθ₂ f n) }
  refine ⟨((postcompBilinear k L T hT.isCocontinuousBilinear).preimage τ).hom, fun m n => ?_⟩
  have h := (postcompBilinear k L T hT.isCocontinuousBilinear).map_preimage τ
  exact congrArg (fun t => (t.hom.app m).app n) h

/-- Isomorphisms between the values of two cocontinuous linear functors out of a Deligne–Kelly
product at the objects `m ⊠ n`, natural in `m` and `n`, are the components of an isomorphism
of the two functors. -/
theorem exists_iso_app {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T) {H H' : P ⥤ L}
    (hH : IsCocontinuousLinear k H) (hH' : IsCocontinuousLinear k H')
    (θ : ∀ (m : M) (n : N), H.obj ((T.obj m).obj n) ≅ H'.obj ((T.obj m).obj n))
    (hθ : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      H.map ((T.map f).app n ≫ (T.obj m').map g) ≫ (θ m' n').hom =
        (θ m n).hom ≫ H'.map ((T.map f).app n ≫ (T.obj m').map g)) :
    ∃ i : H ≅ H', ∀ (m : M) (n : N), i.hom.app ((T.obj m).obj n) = (θ m n).hom := by
  have hE := hT.isEquivalence L
  let X : (cocontinuousLinear k P L).FullSubcategory := ⟨H, hH⟩
  let X' : (cocontinuousLinear k P L).FullSubcategory := ⟨H', hH'⟩
  have hθ₁ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      H.map ((T.obj m).map g) ≫ (θ m n').hom = (θ m n).hom ≫ H'.map ((T.obj m).map g) := by
    intro m n n' g
    simpa using hθ (𝟙 m) g
  have hθ₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      H.map ((T.map f).app n) ≫ (θ m' n).hom = (θ m n).hom ≫ H'.map ((T.map f).app n) := by
    intro m m' f n
    simpa using hθ f (𝟙 n)
  let iso : (postcompBilinear k L T hT.isCocontinuousBilinear).obj X ≅
      (postcompBilinear k L T hT.isCocontinuousBilinear).obj X' :=
    ObjectProperty.isoMk _
      (NatIso.ofComponents
        (fun m => NatIso.ofComponents (fun n => θ m n) (fun {n n'} g => hθ₁ m g))
        (fun {m m'} f => NatTrans.ext (funext fun n => hθ₂ f n)))
  refine ⟨(ObjectProperty.ι _).mapIso
    ((postcompBilinear k L T hT.isCocontinuousBilinear).preimageIso iso), fun m n => ?_⟩
  have h := (postcompBilinear k L T hT.isCocontinuousBilinear).map_preimage iso.hom
  exact congrArg (fun t => (t.hom.app m).app n) h

/-- Two cocontinuous linear functors out of a Deligne–Kelly product are isomorphic as soon as
their values at the objects `m ⊠ n` are isomorphic, naturally in `m` and `n`. -/
theorem nonempty_iso {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T) {H H' : P ⥤ L}
    (hH : IsCocontinuousLinear k H) (hH' : IsCocontinuousLinear k H')
    (θ : ∀ (m : M) (n : N), H.obj ((T.obj m).obj n) ≅ H'.obj ((T.obj m).obj n))
    (hθ : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      H.map ((T.map f).app n ≫ (T.obj m').map g) ≫ (θ m' n').hom =
        (θ m n).hom ≫ H'.map ((T.map f).app n ≫ (T.obj m').map g)) :
    Nonempty (H ≅ H') :=
  (hT.exists_iso_app hH hH' θ hθ).elim fun i _ => ⟨i⟩

end IsDeligneKellyProduct

end PrTensor

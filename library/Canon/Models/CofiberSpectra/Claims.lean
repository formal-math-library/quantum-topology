import Canon.AlgebraicTopology.Spectrum.Symmetric.CofiberSpectra


namespace CofiberSpectra

open CategoryTheory Limits unitInterval OnePoint

universe u

def KPiStatement : Prop :=
  ∀ (A : Type u) (t₁ t₂ : TopologicalSpace A),
    (∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : K → A),
      @Continuous K A _ t₁ g ↔ @Continuous K A _ t₂ g) →
    ∀ (a : A) (d : ℕ), ∃ e : @HomotopyGroup (Fin d) A t₁ a ≃ @HomotopyGroup (Fin d) A t₂ a,
      ∀ (p : @GenLoop (Fin d) A t₁ a) (q : @GenLoop (Fin d) A t₂ a), (⇑p.1 = ⇑q.1) →
        e (Quotient.mk _ p) = Quotient.mk _ q

def LevelCGWHStatement : Prop :=
  ∀ (A B : Type u) [TopologicalSpace A] [TopologicalSpace B] [CompactlyGeneratedSpace A]
    [CompactlyGeneratedSpace B] [WeakHausdorffSpace.{u} A] [WeakHausdorffSpace.{u} B]
    (f : C(A, B)) (a₀ : A),
    (CompactlyGeneratedSpace (SuspCarrier a₀) ∧ WeakHausdorffSpace.{u} (SuspCarrier a₀)) ∧
    (CompactlyGeneratedSpace (ContinuousMap.ReducedCone f a₀) ∧
      WeakHausdorffSpace.{u} (ContinuousMap.ReducedCone f a₀))

def LoopWHStatement : Prop :=
  ∀ (A : Type u) [TopologicalSpace A] [WeakHausdorffSpace.{u} A] (a : A),
    WeakHausdorffSpace.{u} (TopCat.toCompactlyGenerated.{u, u}.obj (TopCat.of (Path a a)))

def SuspSpectrumStatement : Prop := ∀ X : TopSpectrum.{u}, Nonempty (SuspSpectrum X)

def LoopSpectrumStatement : Prop := ∀ X : TopSpectrum.{u}, Nonempty (LoopSpectrum X)

def NaiveSuspStatement : Prop :=
  ∀ (X : TopSpectrum.{u}) (S : SuspSpectrum X) (k : ℤ),
    ∃ φ : X.homotopyGroup k ⟶ S.spectrum.homotopyGroup (1 + k),
      ∀ (d e : ℕ) (hd : (d : ℤ) = k + e) (he : (-k).toNat + 2 ≤ e)
        (hd' : ((d + 1 : ℕ) : ℤ) = 1 + k + e) (he' : (-(1 + k)).toNat + 2 ≤ e)
        (x : HomotopyGroup (Fin d) (X.X e) (X.base e)),
        φ (levelClass X k hd he x) = levelClass S.spectrum (1 + k) hd' he'
          (transport ⟨S.level e, (S.level e).continuous⟩ (S.level_base e) (d + 1)
            (HomotopyGroup.suspMap x))

def LoopMapBijectiveStatement : Prop :=
  ∀ (A : Type u) [TopologicalSpace A] (a : A) (d : ℕ),
    Function.Bijective (HomotopyGroup.loopMap (x := a) (d := d))

def NaiveLoopStatement : Prop :=
  ∀ (X : TopSpectrum.{u}) (L : LoopSpectrum X) (k : ℤ),
    ∃ α : L.spectrum.homotopyGroup k ≅ X.homotopyGroup (1 + k),
      ∀ (d e : ℕ) (hd : (d : ℤ) = k + e) (he : (-k).toNat + 2 ≤ e)
        (hd' : ((d + 1 : ℕ) : ℤ) = 1 + k + e) (he' : (-(1 + k)).toNat + 2 ≤ e)
        (x : HomotopyGroup (Fin d) (L.spectrum.X e) (L.spectrum.base e)),
        α.hom (levelClass L.spectrum k hd he x) = levelClass X (1 + k) hd' he'
          (HomotopyGroup.loopMap
            (transport ⟨L.level e, L.continuous_level e⟩ (L.level_base e) d x))

def SimplicialSmashCurryStatement : Prop :=
  ∀ X K Z : PointedSSet.{u},
    ∃ a : (PointedSSet.smash.obj (X, K) ⟶ Z) ≃ (X ⟶ PointedSSet.mappingSpace K Z),
      ∀ (f : PointedSSet.smash.obj (X, K) ⟶ Z) (n m : SimplexCategory) (x : X.right.obj (.op n))
        (k : K.right.obj (.op m)) (θ : m ⟶ n),
        ((a f).right.app (.op n) x).1.app (.op m) (k, SSet.stdSimplex.objEquiv.symm θ) =
          (pushout.inl _ _ ≫ f.right).app (.op m) (X.right.map θ.op x, k)

end CofiberSpectra

import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ConstantTuples
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SpreadProducts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelValues
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DivisorDegrees

/-!
# The functions of a degree, times a kernel

Let `W' ⟶ V × T` be an affine family over a product with a stack `T` with weights, the powers of an
invertible class `c`, and let `K` be a kernel on local systems with values in `T` and line bundles,
whose inverse image to tuples of points is inverse to the product of the values of `c`.  Then the
functions of degree `m` at tuples of `m` points, times the kernel, come from local systems with
values in `V`.  At the tuple `(x, .., x)` they are the functions on `W'` of weight `c ^ m`, times a
line, at the value of the local system at `x`.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `MainEquivalence.exists_iso_kernelAt`: products with a kernel and their values at points.
* `MainEquivalence.exists_iso_timesKernel`: the functions of a degree, times a kernel.
-/

universe u

open CategoryTheory MonoidalCategory Opposite DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence AlgebraicGeometry InfinityCat LanglandsTheory LanglandsTheory.BunPicard
  ClassicalLanglands

noncomputable section

namespace MainEquivalence

section Functors

variable {C D D' E : Type*} [Category* C] [Category* D] [Category* D'] [Category* E] {F : C ⥤ D}
  {G : D ⥤ E} {F' : C ⥤ D'} {G' : D' ⥤ E} {M N : C}

/-- Images of an isomorphism in a square of functors. -/
theorem exists_iso_map_map_eq (h : F ⋙ G = F' ⋙ G') (u : M ≅ N) {M' N' : D} (h₁ : M' = F.obj M)
    (h₂ : F.obj N = N') : ∃ (a : M' ≅ N') (h₃ : _) (h₄ : _),
      G.map a.hom = eqToHom h₃ ≫ G'.map (F'.map u.hom) ≫ eqToHom h₄ := by
  subst h₁ h₂
  exact ⟨F.mapIso u, Functor.congr_obj h M, (Functor.congr_obj h N).symm,
    Functor.congr_hom h u.hom⟩

/-- An isomorphism that is taken away again, in a square of functors. -/
theorem exists_iso_map_comp_map_eq (h : F ⋙ G = F' ⋙ G') (j : M ≅ N) {N' : D} (h₁ : F.obj N = N')
    {P Q : D'} (h₂ : P = F'.obj N) (e : F'.obj M ≅ Q) : ∃ (e' : P ≅ Q) (h₃ : _) (h₄ : _),
      G.map (F.map j.hom ≫ eqToHom h₁) ≫ eqToHom h₃ ≫ G'.map e'.hom =
        eqToHom h₄ ≫ G'.map e.hom := by
  subst h₁ h₂
  refine ⟨F'.mapIso j.symm ≪≫ e, Functor.congr_obj h N, Functor.congr_obj h M, ?_⟩
  have h' := Functor.congr_hom h j.hom
  rw [Functor.comp_map, Functor.comp_map] at h'
  simp only [eqToHom_refl, Category.comp_id, h', Category.assoc, eqToHom_trans_assoc,
    Category.id_comp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp]
  rw [← G'.map_comp_assoc, ← F'.map_comp, Iso.hom_inv_id, F'.map_id, G'.map_id, Category.id_comp]

/-- Images of the inverse of an image. -/
theorem exists_map_inv_eq {θ : M ≅ N} {M' N' : D} {θ' : M' ≅ N'}
    (h : ∃ h h', θ' = eqToIso h ≪≫ F.mapIso θ ≪≫ eqToIso h') {P Q : E} {f : P ⟶ Q}
    (hf : ∃ h h', f = eqToHom h ≫ G.map (F.map θ.inv) ≫ eqToHom h') :
    ∃ h h', G.map θ'.inv = eqToHom h ≫ f ≫ eqToHom h' := by
  obtain ⟨h₁, h₂, rfl⟩ := h
  obtain ⟨h₃, h₄, rfl⟩ := hf
  exact ⟨(congrArg G.obj h₂).symm.trans h₃.symm, h₄.symm.trans (congrArg G.obj h₁).symm, by
    simp [eqToHom_map]⟩

/-- A composite in the first factor. -/
theorem comp_tensorHom_eq_comp_whiskerRight [MonoidalCategory C] {A A₁ A₂ B B₁ : C} {f : M ⟶ A ⊗ B}
    {x : A ⟶ A₁} {y : B ⟶ B₁} {m : M ⟶ A₁ ⊗ B₁} (h : f ≫ (x ⊗ₘ y) = m) {w : A₁ ⟶ A₂} {z : A ⟶ A₂}
    (hz : z = x ≫ w) : f ≫ (z ⊗ₘ y) = m ≫ w ▷ B₁ := by
  subst hz h
  rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

end Functors

section Kernel

variable {k : Type u} [Field k] [CharZero k]

theorem isMonoidal_colourPullback_of_comp {X Y Z : Prestack k} {φ : X ⟶ Y} {ψ : Y ⟶ Z} {χ : X ⟶ Z}
    (w : φ ≫ ψ = χ) : NatTrans.IsMonoidal (eqToHom (colourPullback_of_comp w)) :=
  have := quasicategory_dgAlgebra k
  isMonoidal_pullbackColourMap_comp (isCoCartesianFamily_moduleFamilyProj k) w

variable {A L S W V Z Z₁ Z₂ B B₁ B₂ : Prestack k} {p : S ⟶ A} {b : S ⟶ L} [IsIso (prod.lift p b)]

/-- The value at a point of an arrow to a product with a kernel is an image of it. -/
theorem isProductImage_kernelAt {K : sheafColours (prod L V)} {f : W ⟶ V} (τ : point k ⟶ W)
    {R : sheafColours (prod A W)} {C : sheafColours (prod S W)}
    (φ : (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj R ⟶
      (colourPullback (overFactors p b W)).obj C ⊗
        (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).obj
          ((colourPullback (prod.snd A (prod L V))).obj K)) :
    IsProductImage (colourPullback (factorsAt p b τ)) φ (kernelAt τ φ) :=
  ⟨_, _, _, rfl⟩

variable {π₁ : Z ⟶ Z₁} {π₂ : Z ⟶ Z₂} {r : prod S W ⟶ Z} {r₁ : prod A W ⟶ Z₁} {r₂ : prod L W ⟶ Z₂}

/-- **Products with a kernel.**  A sheaf on `Z` that is the product of sheaves from `Z₁` and `Z₂`
gives one on `S × W`, where `S = A × L`, and the sheaf from `Z₂` may be a kernel there.  If a point
of `W` goes to `Y` over `Z`, and if the factors are there those of a product on `B`, then so are the
values at this point. -/
theorem exists_iso_kernelAt (hr₁ : r ≫ π₁ = prod.map p (𝟙 W) ≫ r₁)
    (hr₂ : r ≫ π₂ = prod.map b (𝟙 W) ≫ r₂) {M : sheafColours Z₁} {C : sheafColours Z}
    {N : sheafColours Z₂} (φ : (colourPullback π₁).obj M ≅ C ⊗ (colourPullback π₂).obj N)
    {C₀ : sheafColours (prod S W)} (hC₀ : (colourPullback r).obj C = C₀) {f : W ⟶ V}
    {K : sheafColours (prod L V)}
    (j : (colourPullback r₂).obj N ≅ (colourPullback (prod.map (𝟙 L) f)).obj K) :
    ∃ φ' : (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj ((colourPullback r₁).obj M) ≅
        (colourPullback (overFactors p b W)).obj C₀ ⊗
          (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).obj
            ((colourPullback (prod.snd A (prod L V))).obj K),
      -- a point of `W`
      ∀ {Y Y₁ Y₂ : Prestack k} {τ : point k ⟶ W} {ν : S ⟶ Y} {δ : Y ⟶ Z}
        (_ : atPoint S τ ≫ r = ν ≫ δ) {ν₁ : A ⟶ Y₁} {δ₁ : Y₁ ⟶ Z₁}
        (_ : atPoint A τ ≫ r₁ = ν₁ ≫ δ₁) {ν₂ : L ⟶ Y₂} {δ₂ : Y₂ ⟶ Z₂}
        (_ : atPoint L τ ≫ r₂ = ν₂ ≫ δ₂) {ρ₁ : Y ⟶ Y₁} {ρ₂ : Y ⟶ Y₂} (_ : ν ≫ ρ₁ = p ≫ ν₁)
        (_ : ν ≫ ρ₂ = b ≫ ν₂) (_ : δ ≫ π₁ = ρ₁ ≫ δ₁) (_ : δ ≫ π₂ = ρ₂ ≫ δ₂)
        -- a product on `B`
        {ε : Y ⟶ B} {ε₁ : Y₁ ⟶ B₁} {ε₂ : Y₂ ⟶ B₂} {σ₁ : B ⟶ B₁} {σ₂ : B ⟶ B₂}
        (_ : ρ₁ ≫ ε₁ = ε ≫ σ₁) (_ : ρ₂ ≫ ε₂ = ε ≫ σ₂) {M' : sheafColours B₁}
        {C' : sheafColours B} {N' : sheafColours B₂}
        {ψ : (colourPullback σ₁).obj M' ≅ C' ⊗ (colourPullback σ₂).obj N'}
        {u : (colourPullback δ₁).obj M ≅ (colourPullback ε₁).obj M'}
        {e : (colourPullback δ₂).obj N ≅ (colourPullback ε₂).obj N'} {C₁ C₁' : sheafColours Y}
        (_ : (colourPullback δ).obj C = C₁) (_ : (colourPullback ε).obj C' = C₁') {c : C₁ ⟶ C₁'}
        (_ : ∀ {φ₁ : (colourPullback ρ₁).obj ((colourPullback δ₁).obj M) ⟶
            C₁ ⊗ (colourPullback ρ₂).obj ((colourPullback δ₂).obj N)}
          (_ : IsProductImage (colourPullback δ) φ.hom φ₁)
          {ψ₁ : (colourPullback ρ₁).obj ((colourPullback ε₁).obj M') ⟶
            C₁' ⊗ (colourPullback ρ₂).obj ((colourPullback ε₂).obj N')}
          (_ : IsProductImage (colourPullback ε) ψ.hom ψ₁),
            φ₁ ≫ (c ⊗ₘ (colourPullback ρ₂).map e.hom) = (colourPullback ρ₁).map u.hom ≫ ψ₁)
        -- its values
        {v : S ⟶ B} {v₁ : A ⟶ B₁} {v₂ : L ⟶ B₂} (_ : ν ≫ ε = v) (_ : ν₁ ≫ ε₁ = v₁)
        (_ : ν₂ ≫ ε₂ = v₂) {C₀' : sheafColours S} {ψ' : (colourPullback p).obj
          ((colourPullback v₁).obj M') ⟶ C₀' ⊗ (colourPullback b).obj ((colourPullback v₂).obj N')}
        (_ : IsProductImage (colourPullback v) ψ.hom ψ')
        {c' : (colourPullback (atPoint S τ)).obj C₀ ⟶ C₀'}
        (_ : ∃ h h', c' = eqToHom h ≫ (colourPullback ν).map c ≫ eqToHom h'),
        ∃ (a : (colourPullback (atPoint A τ)).obj ((colourPullback r₁).obj M) ≅
            (colourPullback v₁).obj M')
          (e' : (colourPullback (atPoint L (τ ≫ f))).obj K ≅ (colourPullback v₂).obj N'),
          kernelAt τ φ'.hom ≫ (c' ⊗ₘ (colourPullback b).map e'.hom) =
            (colourPullback p).map a.hom ≫ ψ' := by
  have ho₁ : prod.map (𝟙 A) (prod.snd L W) ≫ r₁ = (overFactors p b W ≫ r) ≫ π₁ := by
    rw [Category.assoc, hr₁, ← Category.assoc, overFactors_map_id]
  have ho₂ : (overFactors p b W ≫ r) ≫ π₂ = prod.snd A (prod L W) ≫ r₂ := by
    rw [Category.assoc, hr₂, ← Category.assoc, overFactors_map, prodMap_id, prodMap_id,
      Category.id_comp]
  obtain ⟨φ₁, h₁⟩ := exists_isProductImage (F := colourPullback (overFactors p b W ≫ r))
    (φ := φ.hom) (colourPullback_obj_eq ho₁ M)
    ((Functor.congr_obj (colourPullback_of_comp rfl) C).symm.trans
      (congrArg (colourPullback (overFactors p b W)).obj hC₀)) (colourPullback_obj_eq ho₂ N)
  have := h₁.isIso
  have hK := colourPullback_obj_eq (prod.map_snd (𝟙 A) (prod.map (𝟙 L) f)).symm K
  obtain ⟨t, ht⟩ : ∃ t : (colourPullback (prod.snd A (prod L W))).obj
      ((colourPullback r₂).obj N) ≅ (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).obj
        ((colourPullback (prod.snd A (prod L V))).obj K),
      t.hom = (colourPullback (prod.snd A (prod L W))).map j.hom ≫ eqToHom hK :=
    ⟨(colourPullback (prod.snd A (prod L W))).mapIso j ≪≫ eqToIso hK, rfl⟩
  obtain ⟨φ', hφ'⟩ : ∃ φ' : (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj
      ((colourPullback r₁).obj M) ≅ (colourPullback (overFactors p b W)).obj C₀ ⊗
        (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).obj
          ((colourPullback (prod.snd A (prod L V))).obj K), φ'.hom = φ₁ ≫ _ ◁ t.hom :=
    ⟨asIso φ₁ ≪≫ whiskerLeftIso _ t, rfl⟩
  refine ⟨φ', ?_⟩
  intro Y Y₁ Y₂ τ ν δ h ν₁ δ₁ h₁' ν₂ δ₂ h₂' ρ₁ ρ₂ hρ₁ hρ₂ hδ₁ hδ₂ ε ε₁ ε₂ σ₁ σ₂ hσ₁ hσ₂ M' C' N' ψ u
    e C₁ C₁' hC₁ hC₁' c H v v₁ v₂ hv hv₁ hv₂ C₀' ψ' hψ' c' hc'
  have hat : atPoint L τ ≫ prod.map (𝟙 L) f = atPoint L (τ ≫ f) := by
    rw [atPoint, prod.lift_map, Category.comp_id, Category.assoc, atPoint]
  have h₀ : factorsAt p b τ ≫ overFactors p b W ≫ r = ν ≫ δ := by
    rw [← Category.assoc, factorsAt_overFactors, h]
  have hsnd : factorsAt p b τ ≫ prod.snd A (prod L W) = b ≫ atPoint L τ := by
    rw [comp_atPoint, factorsAt, prod.lift_snd]
  have hsq {X Y Y' Z : Prestack k} {φ : X ⟶ Y} {ψ : Y ⟶ Z} {φ' : X ⟶ Y'} {ψ' : Y' ⟶ Z}
      (w : φ ≫ ψ = φ' ≫ ψ') :
      colourPullback ψ ⋙ colourPullback φ = colourPullback ψ' ⋙ colourPullback φ' :=
    (colourPullback_of_comp w).trans (colourPullback_of_comp rfl).symm
  -- the isomorphisms of the factors
  obtain ⟨a, ha⟩ := exists_iso_map_map_eq (hsq hρ₁.symm) u (colourPullback_obj_eq h₁' M)
    (Functor.congr_obj (colourPullback_of_comp hv₁) M')
  obtain ⟨e₁, h₃, h₄, he₁⟩ := exists_iso_map_map_eq (hsq hρ₂.symm) e (colourPullback_obj_eq h₂' N)
    (Functor.congr_obj (colourPullback_of_comp hv₂) N')
  obtain ⟨e', h₅, h₆, he'⟩ := exists_iso_map_comp_map_eq (hsq hsnd) j hK
    (Functor.congr_obj (colourPullback_of_comp hat) K).symm e₁
  have hk : IsProductImage (colourPullback (factorsAt p b τ)) (φ₁ ≫ _ ◁ t.hom)
      (kernelAt τ φ'.hom) := hφ' ▸ isProductImage_kernelAt τ φ'.hom
  have i₁ := isMonoidal_colourPullback_of_comp h₀
  have i₂ := isMonoidal_colourPullback_of_comp (φ := ν) (ψ := δ) rfl
  have i₃ := isMonoidal_colourPullback_of_comp hv
  exact ⟨a, e', IsProductImage.comp_of_images (colourPullback_of_comp h₀)
    (colourPullback_of_comp rfl) (colourPullback_of_comp hv) (colourPullback_obj_eq hδ₁.symm M) hC₁
    (colourPullback_obj_eq hδ₂ N) (colourPullback_obj_eq hσ₁ M') hC₁'
    (colourPullback_obj_eq hσ₂.symm N') H h₁ hk hψ' ha hc'
    ⟨h₅, h₆.trans h₃, h₄, by rw [ht, he', he₁, eqToHom_trans_assoc]⟩⟩

end Kernel

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {W' V T : Prestack k} {G H : Type u}
  [CommRing G] [HopfAlgebra k G] [ConnectedSpace (PrimeSpectrum G)] [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k G ⟶ (prod V T).obj}
  (hη : IsClassifyingStack k G η) (hG : HopfAlgebra.IsReductive k G)
  (hW : IsPerfectArtinStack (localSystems X (prod V T))) {η' : classifyingPoints k H ⟶ V.obj}
  (hη' : IsClassifyingStack k H η') (hH : HopfAlgebra.IsReductive k H)
  (hV : IsPerfectArtinStack (localSystems X V)) {f : W' ⟶ prod V T}
  {c : (SheafClasses T)ˣ} {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}
  (d : FunctionDegrees c β) (hW' : IsDerivedStack W'.obj) (hT : IsDerivedStack T.obj)
  (hT' : IsPerfectArtinStack T) (hf : SSet.leftFibrations (Hom.points f))
  (ha : IsAffineMorphism (Hom.points f))
  (hc : HasWeights T fun n : ℤ => ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T)) (m : ℕ)

include hη hG hW hη' hH hV hW' hT hT' hf ha hc in
/-- **The functions of a degree, times a kernel**, at constant tuples. -/
theorem exists_iso_timesKernel
    {K : sheafColours (prod (localSystems X T) (bunStack X (lineUnits k)).deRham)}
    (hK : pullbackClass (prod.map (𝟙 _) (divisorOfTuple X (ULift.{u} (Fin (m + 1)))))
      (toSkeleton K) * valuesClass (universalMap X T) (fun _ => (c : SheafClasses T)) = 1) :
    ∃ (R : sheafColours (prod (localSystems X V) (tuplesDeRham X (ULift.{u} (Fin (m + 1))))))
      (φ : (colourPullback (prod.map (𝟙 _) (prod.snd (localSystems X T) _))).obj R ≅
        (colourPullback (overFactors (localSystemsMap X (prod.fst V T))
            (localSystemsMap X (prod.snd V T)) _)).obj
              ((toSheafColours _).obj (d.atTuples (m + 1)).obj) ⊗
          (colourPullback (prod.map (𝟙 _) (prod.map (𝟙 _) (divisorOfTuple X _)))).obj
            ((colourPullback (prod.snd (localSystems X V) _)).obj K)),
      ∀ {N : qcohHo.obj (op (localSystems X (prod V T)))}
        {α : (sheafPullback (localSystemsMap X f)).obj N ⟶ Tori.unitSheaf (localSystems X W')}
        (_ : ∀ M, Function.Bijective fun x : M ⟶ N =>
          (sheafPullback (localSystemsMap X f)).map x ≫ α)
        {t : (d.atTuples (m + 1)).obj ⟶
          (sheafPullback (prod.fst _ (tuplesDeRham X (ULift.{u} (Fin (m + 1)))))).obj N}
        (_ : (sheafPullback (prod.map (localSystemsMap X f) (𝟙 _))).map t ≫
          pullFunctions (prod.map_fst _ _).symm α =
            pullFunctions (restrictToTuple_spreadMap X f _) (d.function m))
        -- a part of the functions
        {A : qcohHo.obj (op (prod V T))} {w : (sheafPullback f).obj A ⟶ Tori.unitSheaf W'}
        (_ : IsDegreePart f (prod.fst V T) (pullbackClass (prod.snd V T)
          ((c ^ (m + 1) : (SheafClasses T)ˣ) : SheafClasses T)) w)
        {𝒱 : sheafColours V} {χ : sheafColours T}
        (_ : toSkeleton χ * ((c ^ (m + 1) : (SheafClasses T)ˣ) : SheafClasses T) = 1)
        (ψ : (colourPullback (prod.fst V T)).obj 𝒱 ≅
          (toSheafColours _).obj A ⊗ (colourPullback (prod.snd V T)).obj χ)
        -- its value at a constant tuple
        {κ : Type u} [Unique κ] (q : ULift.{u} (Fin (m + 1)) → κ) (x : point k ⟶ tuplesDeRham X κ)
        {s : (sheafPullback (evaluationAt (x ≫ entryPoint X default) (prod V T))).obj A ⟶ N}
        (_ : (sheafPullback (localSystemsMap X f)).map s ≫ α =
          pullFunctions (evaluationAt_comp X x default f) w)
        {ψ' : (colourPullback (localSystemsMap X (prod.fst V T))).obj
            ((colourPullback (evaluationAt (x ≫ entryPoint X default) V)).obj 𝒱) ⟶
          (toSheafColours _).obj ((sheafPullback (evaluationAt (x ≫ entryPoint X default)
            (prod V T))).obj A) ⊗ (colourPullback (localSystemsMap X (prod.snd V T))).obj
              ((colourPullback (evaluationAt (x ≫ entryPoint X default) T)).obj χ)}
        (_ : IsProductImage (colourPullback (evaluationAt (x ≫ entryPoint X default)
          (prod V T))) ψ.hom ψ'),
        ∃ (a : (colourPullback (atPoint _ (x ≫ tuplesDiagonal X q))).obj R ≅
            (colourPullback (evaluationAt (x ≫ entryPoint X default) V)).obj 𝒱)
          (e : (colourPullback (atPoint _ ((x ≫ tuplesDiagonal X q) ≫ divisorOfTuple X _))).obj K ≅
            (colourPullback (evaluationAt (x ≫ entryPoint X default) T)).obj χ),
          kernelAt (x ≫ tuplesDiagonal X q) φ.hom ≫ (valueOver (x ≫ tuplesDiagonal X q) t ⊗ₘ
            (colourPullback (localSystemsMap X (prod.snd V T))).map e.hom) =
              (colourPullback (localSystemsMap X (prod.fst V T))).map a.hom ≫ ψ' ≫
                (toSheafColours _).map s ▷ _ := by
  obtain ⟨M, L, φ₀, hL, key⟩ := exists_spread_product hη hG hW hη' hH hV d hW' hT hT' hf ha hc m
  obtain ⟨j⟩ : Nonempty ((colourPullback (restrictToTuple X T (ULift.{u} (Fin (m + 1))))).obj L ≅
      (colourPullback (prod.map (𝟙 _) (divisorOfTuple X (ULift.{u} (Fin (m + 1)))))).obj K) := by
    refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_
    have h := congrArg (pullbackClass (restrictToTuple X T (ULift.{u} (Fin (m + 1))))) hL
    rw [map_mul, map_one, pullbackClass_restrictToTuple] at h
    exact (toSkeleton_colourPullback _ _).trans ((left_inv_eq_right_inv h
      ((mul_comm _ _).trans hK)).trans (toSkeleton_colourPullback _ _).symm)
  obtain ⟨φ, hφ⟩ := exists_iso_kernelAt (B := prod V T) (B₁ := V) (B₂ := T)
    (restrictToTuple_spreadMap X (prod.fst V T) _) (restrictToTuple_spreadMap X (prod.snd V T) _)
    φ₀ (colourPullback_toSheafColours_obj _ _) j
  refine ⟨_, φ, ?_⟩
  intro N α hα t ht A w hw 𝒱 χ hχ ψ κ _ q x s hs ψ' hψ'
  obtain ⟨θ, u, e, hθ, hu⟩ := key hw hχ ψ q
  have hν (B : Prestack k) : (atPoint (localSystems X B) x ≫ restrictToTuple X B κ) ≫
      entryValue X B default = evaluationAt (x ≫ entryPoint X default) B :=
    (Category.assoc _ _ _).trans (atPoint_restrictToTuple_entryValue B x default)
  have hd (B : Prestack k) := atPoint_restrictToTuple_spreadDiagonal (W := B) X x q
  obtain ⟨θ', hθ', h⟩ := exists_iso_pullFunctions _ (atPoint_restrictToTuple_spreadMap X x f)
    (restrictToTuple_spreadMap X f _) (atPoint_map _ _ (localSystemsMap X f)) _
    (evaluationAt_comp X x default f) (hd _).symm (hd _).symm (hν _) (hν _) hθ
  obtain ⟨a, e', he⟩ := hφ (hd _) (hd _) (hd _)
    (atPoint_restrictToTuple_spreadMap X x (prod.fst V T))
    (atPoint_restrictToTuple_spreadMap X x (prod.snd V T))
    (spreadDiagonal_spreadMap X (prod.fst V T) q) (spreadDiagonal_spreadMap X (prod.snd V T) q)
    (spreadMap_entryValue X (prod.fst V T) default) (spreadMap_entryValue X (prod.snd V T) default)
    (colourPullback_toSheafColours_obj _ _) (colourPullback_toSheafColours_obj _ _) hu (hν _)
    (hν _) (hν _) hψ' (exists_map_inv_eq hθ' ⟨_, _, colourPullback_toSheafColours_map _ θ.inv⟩)
  refine ⟨a, e', (comp_tensorHom_eq_comp_whiskerRight he ?_).trans (Category.assoc _ _ _)⟩
  have hval : (sheafPullback (atPoint (localSystems X (prod V T)) (x ≫ tuplesDiagonal X q))).map t ≫
      eqToHom (pullback_atPoint_fst (x ≫ tuplesDiagonal X q) N) = θ'.inv ≫ s :=
    (Iso.eq_inv_comp θ').2 ((hα _).1 ((congrArg (· ≫ α) (Functor.map_comp _ _ _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (map_atPoint_comp _ ht _)).trans
        (h.trans hs.symm)))))
  exact (congrArg (toSheafColours _).map hval).trans (Functor.map_comp _ _ _)

end MainEquivalence

import Canon.NumberTheory.ArithmeticDuality.AlgebraicGroup

universe w' w v v' u u'

open CategoryTheory Limits Opposite NumberField IsDedekindDomain

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {L : D ⥤ C} {R : C ⥤ D}

/-- Pulled back along the identity adjunction `𝟭 ⊣ 𝟭`, a `1`-cocycle is unchanged. -/
theorem PresheafOfGroups.OneCocycle.pullbackAdj_id {G : Cᵒᵖ ⥤ GrpCat.{w}} {I : Type w'}
    {U : I → C} (γ : OneCocycle G U) (i j : I) {T : C} (a : T ⟶ U i) (b : T ⟶ U j) :
    (γ.pullbackAdj Adjunction.id).ev i j a b = γ.ev i j a b := by
  change γ.ev i j (a ≫ 𝟙 _) (b ≫ 𝟙 _) = γ.ev i j a b
  rw [Category.comp_id, Category.comp_id]

/-- At the adjoints `a♯ = φ(a)`, `b♯ = φ(b)` of arrows `a : L T ⟶ Uᵢ`, `b : L T ⟶ Uⱼ`, the
pulled-back cocycle takes the value `γ_{ij}(a, b)`. -/
theorem PresheafOfGroups.OneCocycle.pullbackAdj_homEquiv (adj : L ⊣ R) {G : Cᵒᵖ ⥤ GrpCat.{w}}
    {I : Type w'} {U : I → C} (γ : OneCocycle G U) (i j : I) {T : D} (a : L.obj T ⟶ U i)
    (b : L.obj T ⟶ U j) :
    (γ.pullbackAdj adj).ev i j (adj.homEquiv _ _ a) (adj.homEquiv _ _ b) = γ.ev i j a b := by
  change γ.ev i j ((adj.homEquiv _ _).symm (adj.homEquiv _ _ a))
    ((adj.homEquiv _ _).symm (adj.homEquiv _ _ b)) = _
  simp only [Equiv.symm_apply_apply]

/-- Along the identity adjunction a covering family is carried to itself. -/
theorem GrothendieckTopology.CoveringFamily.pullbackAdj_id (J : GrothendieckTopology C)
    (𝒰 : J.CoveringFamily.{w'}) : CoveringFamily.pullbackAdj Adjunction.id J 𝒰 = 𝒰 :=
  rfl

/-- Along the identity adjunction `𝟭 ⊣ 𝟭`, the pullback of Čech classes is the identity of
`Ȟ¹(G)`. -/
theorem GrothendieckTopology.cechH1PullbackAdj_id (J : GrothendieckTopology C)
    (G : Cᵒᵖ ⥤ GrpCat.{w}) (x : J.cechH1.{w'} G) :
    GrothendieckTopology.cechH1PullbackAdj Adjunction.id J J G x = x := by
  obtain ⟨𝒰, y, rfl⟩ := (J.cechH1Diagram G).ιColimitType_jointly_surjective x
  obtain ⟨γ⟩ := y
  change (J.cechH1Diagram G).ιColimitType 𝒰 (Quot.mk _ (γ.pullbackAdj Adjunction.id)) =
    (J.cechH1Diagram G).ιColimitType 𝒰 (Quot.mk _ γ)
  refine congrArg _ (Quot.sound ⟨1, fun i j T a b => ?_⟩)
  simp only [PresheafOfGroups.Cochain₀.one_apply, map_one, one_mul, mul_one]
  exact congrArg₂ (fun a b => γ.ev i j a b) (Category.comp_id a) (Category.comp_id b)

/-- The pullback of Čech classes is a map of pointed sets: the trivial class goes to the
trivial class. -/
theorem GrothendieckTopology.cechH1PullbackAdj_one [HasTerminal C] [HasTerminal D]
    (adj : L ⊣ R) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [L.IsCocontinuous K J] (G : Cᵒᵖ ⥤ GrpCat.{w}) :
    GrothendieckTopology.cechH1PullbackAdj adj J K G (1 : J.cechH1.{w'} G) = 1 :=
  (K.cechH1Diagram (L.op ⋙ G)).ιColimitType_map
    (ObjectProperty.homMk (X := CoveringFamily.pullbackAdj adj K J.terminalCoveringFamily)
      (Y := K.terminalCoveringFamily) ⟨fun _ => PUnit.unit, fun _ => terminal.from _⟩).op
    (PresheafOfGroups.OneCocycle.class 1)

/-- On the class of a cocycle `γ` on a covering `{Uᵢ}`, the pullback is the class of `R^*γ` on
`{R Uᵢ}`. -/
theorem GrothendieckTopology.cechH1PullbackAdj_ιColimitType (adj : L ⊣ R)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [L.IsCocontinuous K J]
    (G : Cᵒᵖ ⥤ GrpCat.{w}) (𝒰 : (J.CoveringFamily.{w'})ᵒᵖ)
    (γ : PresheafOfGroups.OneCocycle G 𝒰.unop.obj.obj) :
    GrothendieckTopology.cechH1PullbackAdj adj J K G ((J.cechH1Diagram G).ιColimitType 𝒰 γ.class) =
      (K.cechH1Diagram (L.op ⋙ G)).ιColimitType
        (op (CoveringFamily.pullbackAdj adj K 𝒰.unop)) (γ.pullbackAdj adj).class :=
  rfl

end CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- Restriction `H¹(k,G) → H¹(L,G)` sends the trivial class (the trivial torsor) to the trivial
class. -/
theorem fppfH1BaseChange_one {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]
    (L : Type u) [CommRing L] [Algebra k L] : fppfH1BaseChange G L 1 = 1 :=
  GrothendieckTopology.cechH1PullbackAdj_one _ _ _ _

/-- Restriction `H¹(k,G) → H¹(L,G)` sends the class of a cocycle on an fppf covering `{Uᵢ}` of
`Spec k` to the class of its base change on `{Uᵢ ×_k L}`. -/
theorem fppfH1BaseChange_ιColimitType {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]
    (L : Type u) [CommRing L] [Algebra k L]
    (𝒰 : ((fppfTopology.over (Spec (.of k))).CoveringFamily.{u})ᵒᵖ)
    (γ : PresheafOfGroups.OneCocycle (yonedaGrpObj G) 𝒰.unop.obj.obj) :
    fppfH1BaseChange G L
        (((fppfTopology.over (Spec (.of k))).cechH1Diagram (yonedaGrpObj G)).ιColimitType 𝒰
          γ.class) =
      ((fppfTopology.over (Spec (.of L))).cechH1Diagram
          ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap k L)))).op ⋙
            yonedaGrpObj G)).ιColimitType
        (op (GrothendieckTopology.CoveringFamily.pullbackAdj
          (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap k L)))) _ 𝒰.unop))
        (γ.pullbackAdj (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap k L))))).class :=
  rfl

variable {K : Type u} [Field K] [NumberField K] (G : Over (Spec (.of K))) [GrpObj G]

/-- The components of the localization map (5.12.28) are the restrictions `H¹(K,G) → H¹(K_w,G)`
at every archimedean place and `H¹(K,G) → H¹(K_v,G)` at every finite place. -/
theorem fppfH1Localization_apply (x : fppfH1 (Spec (.of K)) G) (w : InfinitePlace K)
    (v : HeightOneSpectrum (𝓞 K)) :
    (fppfH1Localization G x).1 w = fppfH1BaseChange G w.Completion x ∧
      (fppfH1Localization G x).2 v = fppfH1BaseChange G (v.adicCompletion K) x :=
  ⟨rfl, rfl⟩

/-- The trivial class lies in `Ш¹(K,G)`: the trivial torsor has points everywhere locally. -/
theorem one_mem_tateShafarevichSet : (1 : fppfH1 (Spec (.of K)) G) ∈ tateShafarevichSet G :=
  Prod.ext (funext fun w => fppfH1BaseChange_one G w.Completion)
    (funext fun v => fppfH1BaseChange_one G (v.adicCompletion K))

/-- The trivial class lies in `Ш¹_S(K,G)` for every finite set `S` of places. -/
theorem one_mem_sTateShafarevichSet (S : Finset (InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K))) :
    (1 : fppfH1 (Spec (.of K)) G) ∈ sTateShafarevichSet G S :=
  And.intro (fun w _ => fppfH1BaseChange_one G w.Completion)
    (fun v _ => fppfH1BaseChange_one G (v.adicCompletion K))

/-- With no places excluded, `Ш¹_∅(K,G) = Ш¹(K,G)`. -/
theorem sTateShafarevichSet_empty : sTateShafarevichSet G ∅ = tateShafarevichSet G := by
  ext x
  constructor
  · rintro ⟨h₁, h₂⟩
    show fppfH1Localization G x = 1
    exact Prod.ext (funext fun w => h₁ w (Finset.notMem_empty _))
      (funext fun v => h₂ v (Finset.notMem_empty _))
  · intro h
    change fppfH1Localization G x = 1 at h
    exact And.intro (fun w _ => congrFun (congrArg Prod.fst h) w)
      (fun v _ => congrFun (congrArg Prod.snd h) v)

/-- Excluding more places gives a larger set: `S ⊆ T → Ш¹_S(K,G) ⊆ Ш¹_T(K,G)`. -/
theorem sTateShafarevichSet_mono {S T : Finset (InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K))}
    (hST : S ⊆ T) : sTateShafarevichSet G S ⊆ sTateShafarevichSet G T := by
  rintro x ⟨h₁, h₂⟩
  exact And.intro (fun w hw => h₁ w fun h => hw (hST h)) (fun v hv => h₂ v fun h => hv (hST h))

/-- `Ш¹(K,G) ⊆ Ш¹_S(K,G)` for every finite set `S` of places. -/
theorem tateShafarevichSet_subset_sTateShafarevichSet
    (S : Finset (InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K))) :
    tateShafarevichSet G ⊆ sTateShafarevichSet G S := by
  rw [← sTateShafarevichSet_empty G]
  exact sTateShafarevichSet_mono G (Finset.empty_subset S)

end AlgebraicGeometry.Scheme


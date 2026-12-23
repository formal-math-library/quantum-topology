import Canon.Lemmas.SatakeTheory.Existence.KeepsAt

/-!
# Sources of final arrows

Let `F : 𝒴 ⥤ ℳ` be a functor over a base that keeps strongly cocartesian arrows.  An arrow
`F a ⟶ y` over an identity is final if all others factor uniquely through it, so `a` is the value at
`y` of a right adjoint of `F`, which need not exist at other objects.  A functor `S` with natural
final arrows `F (S x) ⟶ T x` keeps the strongly cocartesian arrows out of `x` as soon as some final
arrows to their images under `T` have sources related by a strongly cocartesian arrow.

If `F` has a retraction `E` over the base, final arrows come from arrows `E y ⟶ a` through which all
arrows `E z ⟶ a` factor uniquely: then `y` is the value at `a` of a right adjoint of `E`.

## Main definitions and results

* `SatakeTheory.IsFinalFrom`: final arrows.
* `SatakeTheory.TransportsFinal`: arrows of the base along which final arrows are transported.
* `SatakeTheory.IsCofree`: values of a right adjoint of the retraction.
* `SatakeTheory.KeepsAt.of_final`, `SatakeTheory.KeepsAt.of_transportsFinal`,
  `SatakeTheory.KeepsAt.of_cofree`: kept arrows.
-/

open CategoryTheory Functor InfinityCat

namespace SatakeTheory

variable {𝒳 𝒴 ℳ 𝒮 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* ℳ] [Category* 𝒮]
  {P : 𝒳 ⥤ 𝒮} (Q : 𝒴 ⥤ 𝒮) (M : ℳ ⥤ 𝒮) (F : 𝒴 ⥤ ℳ) (E : ℳ ⥤ 𝒴)

/-- An arrow over an identity from a value of a functor is final if all others to its target factor
uniquely through it. -/
structure IsFinalFrom (s : 𝒮) {a : 𝒴} {y : ℳ} (c : F.obj a ⟶ y) : Prop where
  /-- It lies over the identity. -/
  isHomLift : M.IsHomLift (𝟙 s) c
  /-- The others factor. -/
  existsUnique : ∀ ⦃b : 𝒴⦄ (d : F.obj b ⟶ y), M.IsHomLift (𝟙 s) d →
    ∃! ψ : b ⟶ a, Q.IsHomLift (𝟙 s) ψ ∧ F.map ψ ≫ c = d

/-- Final arrows are transported along an arrow of the base. -/
def TransportsFinal {r s : 𝒮} (f : r ⟶ s) : Prop :=
  ∀ ⦃a a' : 𝒴⦄ ⦃y y' : ℳ⦄ (γ : a ⟶ a') (δ : y ⟶ y') (c : F.obj a ⟶ y) (c' : F.obj a' ⟶ y'),
    Q.IsStronglyCocartesian f γ → M.IsStronglyCocartesian f δ → IsFinalFrom Q M F r c →
      M.IsHomLift (𝟙 s) c' → F.map γ ≫ c' = c ≫ δ → IsFinalFrom Q M F s c'

/-- An arrow over an identity from the value of a functor at an object is cofree if all others to
its target factor uniquely through it. -/
structure IsCofree (s : 𝒮) {y : ℳ} {a : 𝒴} (d : E.obj y ⟶ a) : Prop where
  /-- It lies over the identity. -/
  isHomLift : Q.IsHomLift (𝟙 s) d
  /-- The others factor. -/
  existsUnique : ∀ ⦃z : ℳ⦄ (g : E.obj z ⟶ a), Q.IsHomLift (𝟙 s) g →
    ∃! n : z ⟶ y, M.IsHomLift (𝟙 s) n ∧ E.map n ≫ d = g

variable {Q M F E} {S : 𝒳 ⥤ 𝒴} {T : 𝒳 ⥤ ℳ} {r s : 𝒮} {f : r ⟶ s}

/-- One kept strongly cocartesian arrow is enough. -/
theorem KeepsAt.of_map (hS : S ⋙ Q = P) {x y : 𝒳} (φ : x ⟶ y) [P.IsStronglyCocartesian f φ]
    [Q.IsStronglyCocartesian f (S.map φ)] : KeepsAt P Q S f x := by
  subst hS
  intro z ψ hψ
  let i := IsCocartesian.codomainUniqueUpToIso (S ⋙ Q) f φ ψ
  have hi : (S ⋙ Q).IsHomLift (𝟙 s) i.hom :=
    inferInstanceAs ((S ⋙ Q).IsHomLift (𝟙 s) (IsCocartesian.map (S ⋙ Q) f φ ψ))
  have : Q.IsHomLift (𝟙 s) (S.mapIso i).hom := isHomLift_map_of_comp S Q (𝟙 s) i.hom
  have h : φ ≫ i.hom = ψ := IsCocartesian.fac (S ⋙ Q) f φ ψ
  rw [← h, S.map_comp]
  simpa using (inferInstance : Q.IsStronglyCocartesian (f ≫ 𝟙 s) (S.map φ ≫ (S.mapIso i).hom))

/-- The sources of two final arrows to one object are isomorphic. -/
theorem IsFinalFrom.exists_iso {a a' : 𝒴} {y : ℳ} {c : F.obj a ⟶ y} {c' : F.obj a' ⟶ y}
    (hc : IsFinalFrom Q M F s c) (hc' : IsFinalFrom Q M F s c') :
    ∃ i : a ≅ a', Q.IsHomLift (𝟙 s) i.hom ∧ F.map i.hom ≫ c' = c := by
  obtain ⟨i, ⟨hi, hic⟩, -⟩ := hc'.existsUnique c hc.isHomLift
  obtain ⟨j, ⟨hj, hjc⟩, -⟩ := hc.existsUnique c' hc'.isHomLift
  have key : ∀ {a : 𝒴} {c : F.obj a ⟶ y} (_ : IsFinalFrom Q M F s c) (u : a ⟶ a),
      Q.IsHomLift (𝟙 s) u → F.map u ≫ c = c → u = 𝟙 a := fun {a c} hc u hu h => by
    refine (hc.existsUnique c hc.isHomLift).unique ⟨hu, h⟩ ⟨?_, by simp⟩
    exact IsHomLift.id (IsHomLift.domain_eq Q (𝟙 s) u)
  refine ⟨⟨i, j, key hc _ ?_ ?_, key hc' _ ?_ ?_⟩, hi, hic⟩
  · simpa using (inferInstance : Q.IsHomLift (𝟙 s ≫ 𝟙 s) (i ≫ j))
  · rw [F.map_comp, Category.assoc, hjc, hic]
  · simpa using (inferInstance : Q.IsHomLift (𝟙 s ≫ 𝟙 s) (j ≫ i))
  · rw [F.map_comp, Category.assoc, hic, hjc]

section

variable (hF : F ⋙ M = Q) (hk : ∀ ⦃r s : 𝒮⦄ (f : r ⟶ s) a, KeepsAt Q M F f a) (hQ : HasLifts Q)

include hF hk hQ

/-- All arrows from values of the functor to the target of a final arrow factor uniquely. -/
theorem IsFinalFrom.existsUnique_over {a : 𝒴} {y : ℳ} {c : F.obj a ⟶ y}
    (hc : IsFinalFrom Q M F s c) {b : 𝒴} (d : F.obj b ⟶ y) [M.IsHomLift f d] :
    ∃! ψ : b ⟶ a, Q.IsHomLift f ψ ∧ F.map ψ ≫ c = d := by
  subst hF
  obtain ⟨b', β, hβ⟩ := hQ f (x := b) (IsHomLift.domain_eq M f d)
  have := hk f b β hβ
  let d' := IsStronglyCocartesian.map M f (F.map β) (g := 𝟙 s) (Category.comp_id f).symm d
  have hd : F.map β ≫ d' = d := IsStronglyCocartesian.fac _ _ _ _ _
  obtain ⟨ψ, ⟨hψ, hψd⟩, hu⟩ := hc.existsUnique d' inferInstance
  refine ⟨β ≫ ψ, ⟨?_, by rw [F.map_comp, Category.assoc, hψd, hd]⟩, fun χ ⟨hχ, hχd⟩ => ?_⟩
  · simpa using (inferInstance : (F ⋙ M).IsHomLift (f ≫ 𝟙 s) (β ≫ ψ))
  let χ' := IsStronglyCocartesian.map (F ⋙ M) f β (g := 𝟙 s) (Category.comp_id f).symm χ
  have hχ' : β ≫ χ' = χ := IsStronglyCocartesian.fac _ _ _ _ _
  rw [← hχ']
  refine congrArg (β ≫ ·) (hu χ' ⟨inferInstance, ?_⟩)
  have := isHomLift_map_of_comp F M (𝟙 s) χ'
  have := hc.isHomLift
  have : M.IsHomLift (𝟙 s) (F.map χ' ≫ c) := by
    simpa using (inferInstance : M.IsHomLift (𝟙 s ≫ 𝟙 s) (F.map χ' ≫ c))
  refine IsStronglyCocartesian.ext M f (F.map β) (𝟙 s) ?_
  rw [hd, ← Category.assoc, ← F.map_comp, hχ', hχd]

variable (hS : S ⋙ Q = P) (σ : S ⋙ F ⟶ T) (hσ : ∀ x, IsFinalFrom Q M F (P.obj x) (σ.app x))

include hS σ hσ

/-- **Kept arrows from other final arrows**: it is enough that the sources of some final arrows are
related by a strongly cocartesian arrow. -/
theorem KeepsAt.of_final {x y : 𝒳} (φ : x ⟶ y) [P.IsStronglyCocartesian f φ] {a a' : 𝒴}
    {c : F.obj a ⟶ T.obj x} {c' : F.obj a' ⟶ T.obj y} (hc : IsFinalFrom Q M F r c)
    (hc' : IsFinalFrom Q M F s c') (γ : a ⟶ a') [Q.IsStronglyCocartesian f γ]
    (h : F.map γ ≫ c' = c ≫ T.map φ) : KeepsAt P Q S f x := by
  obtain rfl := IsHomLift.domain_eq P f φ
  obtain rfl := IsHomLift.codomain_eq P f φ
  obtain ⟨i, hi, hic⟩ := (hσ x).exists_iso hc
  obtain ⟨j, hj, hjc⟩ := hc'.exists_iso (hσ y)
  have hγ : Q.IsStronglyCocartesian f (i.hom ≫ γ ≫ j.hom) := by
    simpa using (inferInstance : Q.IsStronglyCocartesian (𝟙 _ ≫ f ≫ 𝟙 _) (i.hom ≫ γ ≫ j.hom))
  have hφ : Q.IsHomLift f (S.map φ) := by
    subst hS
    exact isHomLift_map_of_comp S Q f φ
  have key : S.map φ = i.hom ≫ γ ≫ j.hom := by
    have hM : M.IsHomLift f (σ.app x ≫ T.map φ) := by
      rw [← hic, Category.assoc, ← h, ← hjc, ← F.map_comp_assoc, ← F.map_comp_assoc]
      subst hF
      have := isHomLift_map_of_comp F M f (i.hom ≫ γ ≫ j.hom)
      have := (hσ y).isHomLift
      simpa using (inferInstance : M.IsHomLift (f ≫ 𝟙 _) (F.map (i.hom ≫ γ ≫ j.hom) ≫ σ.app y))
    refine ((hσ y).existsUnique_over hF hk hQ (σ.app x ≫ T.map φ)).unique
      ⟨hφ, σ.naturality φ⟩ ⟨inferInstance, ?_⟩
    rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hjc, h, ← Category.assoc, hic]
  have : Q.IsStronglyCocartesian f (S.map φ) := key ▸ hγ
  exact .of_map hS φ

/-- **Kept arrows from transported final arrows.** -/
theorem KeepsAt.of_transportsFinal (hP : HasLifts P) (hf : TransportsFinal Q M F f) {x : 𝒳}
    (hx : P.obj x = r) (hT : KeepsAt P M T f x) : KeepsAt P Q S f x := by
  obtain ⟨y, φ, hφ⟩ := hP f hx
  obtain rfl := IsHomLift.domain_eq P f φ
  obtain rfl := IsHomLift.codomain_eq P f φ
  have hTφ := hT φ hφ
  obtain ⟨a', γ, hγ⟩ := hQ f (x := S.obj x) (congrArg (fun G : 𝒳 ⥤ 𝒮 => G.obj x) hS)
  have hFγ := hk f _ γ hγ
  have hσx := (hσ x).isHomLift
  have : M.IsHomLift f (σ.app x ≫ T.map φ) := by
    simpa using (inferInstance : M.IsHomLift (𝟙 _ ≫ f) (σ.app x ≫ T.map φ))
  let c' := IsStronglyCocartesian.map M f (F.map γ) (g := 𝟙 _) (Category.comp_id f).symm
    (σ.app x ≫ T.map φ)
  have hc' : F.map γ ≫ c' = σ.app x ≫ T.map φ := IsStronglyCocartesian.fac _ _ _ _ _
  exact .of_final hF hk hQ hS σ hσ φ (hσ x) (hf γ (T.map φ) _ c' hγ hTφ (hσ x) inferInstance hc')
    γ hc'

end

section

variable (hF : F ⋙ M = Q) (hE : E ⋙ Q = M) (e : F ⋙ E ≅ 𝟭 𝒴)
  (he : ∀ a, Q.IsHomLift (𝟙 (Q.obj a)) (e.hom.app a))

include hF hE e he

/-- **Final arrows from cofree ones.** -/
theorem IsCofree.exists_isFinalFrom {y : ℳ} {a : 𝒴} {d : E.obj y ⟶ a} (hd : IsCofree Q M E s d) :
    ∃ c : F.obj a ⟶ y, IsFinalFrom Q M F s c ∧ E.map c ≫ d = e.hom.app a := by
  have := hd.isHomLift
  obtain rfl := IsHomLift.codomain_eq Q (𝟙 s) d
  obtain ⟨c, ⟨hc, hcd⟩, -⟩ := hd.existsUnique (e.hom.app a) (he a)
  refine ⟨c, ⟨hc, fun b g hg => ?_⟩, hcd⟩
  have hb : Q.obj b = Q.obj a := by
    subst hF
    exact IsHomLift.domain_eq M (𝟙 _) g
  have hEg : Q.IsHomLift (𝟙 (Q.obj a)) (E.map g) := by
    subst hE
    exact isHomLift_map_of_comp E Q (𝟙 _) g
  have heb : Q.IsHomLift (𝟙 (Q.obj a)) (e.app b).hom := hb ▸ he b
  have key : ∀ ψ : b ⟶ a, E.map (F.map ψ ≫ c) ≫ d = (e.app b).hom ≫ ψ := fun ψ => by
    rw [E.map_comp, Category.assoc, hcd]
    exact e.hom.naturality ψ
  have hEgd : Q.IsHomLift (𝟙 (Q.obj a)) (E.map g ≫ d) := by
    simpa using (inferInstance : Q.IsHomLift (𝟙 (Q.obj a) ≫ 𝟙 (Q.obj a)) (E.map g ≫ d))
  have hψ : Q.IsHomLift (𝟙 (Q.obj a)) ((e.app b).inv ≫ E.map g ≫ d) := by
    simpa using (inferInstance : Q.IsHomLift (𝟙 (Q.obj a) ≫ 𝟙 (Q.obj a))
      ((e.app b).inv ≫ E.map g ≫ d))
  refine ⟨(e.app b).inv ≫ E.map g ≫ d, ⟨hψ, ?_⟩, fun ψ ⟨_, hψ⟩ => ?_⟩
  · refine (hd.existsUnique (E.map g ≫ d) hEgd).unique ⟨?_, ?_⟩ ⟨hg, rfl⟩
    · subst hF
      have := isHomLift_map_of_comp F M (𝟙 ((F ⋙ M).obj a)) ((e.app b).inv ≫ E.map g ≫ d)
      simpa using (inferInstance : M.IsHomLift (𝟙 ((F ⋙ M).obj a) ≫ 𝟙 ((F ⋙ M).obj a))
        (F.map ((e.app b).inv ≫ E.map g ≫ d) ≫ c))
    · rw [key, Iso.hom_inv_id_assoc]
  · rw [← hψ, key, Iso.inv_hom_id_assoc]

/-- Final arrows from cofree ones form squares with strongly cocartesian arrows. -/
theorem IsCofree.map_comp_eq (hk : ∀ ⦃r s : 𝒮⦄ (f : r ⟶ s) a, KeepsAt Q M F f a) (hQ : HasLifts Q)
    {y y' : ℳ} {a a' : 𝒴} {d : E.obj y ⟶ a} {d' : E.obj y' ⟶ a'} (hd' : IsCofree Q M E s d')
    {c : F.obj a ⟶ y} {c' : F.obj a' ⟶ y'} [M.IsHomLift (𝟙 r) c] [M.IsHomLift (𝟙 s) c']
    (hc : E.map c ≫ d = e.hom.app a) (hc' : E.map c' ≫ d' = e.hom.app a') (γ : a ⟶ a')
    [Q.IsHomLift f γ] (δ : y ⟶ y') [M.IsHomLift f δ] (h : E.map δ ≫ d' = d ≫ γ) :
    F.map γ ≫ c' = c ≫ δ := by
  have hQa : Q.obj a = r := by
    subst hF
    exact IsHomLift.domain_eq M (𝟙 r) c
  obtain ⟨b, α, hα⟩ := hQ f hQa
  have hFα := hk f a α hα
  have hFγ : M.IsHomLift f (F.map γ) := by
    subst hF
    exact isHomLift_map_of_comp F M f γ
  have h₁ : M.IsHomLift f (F.map γ ≫ c') := by
    simpa using (inferInstance : M.IsHomLift (f ≫ 𝟙 s) (F.map γ ≫ c'))
  have h₂ : M.IsHomLift f (c ≫ δ) := by
    simpa using (inferInstance : M.IsHomLift (𝟙 r ≫ f) (c ≫ δ))
  let u := IsStronglyCocartesian.map M f (F.map α) (g := 𝟙 s) (Category.comp_id f).symm
    (F.map γ ≫ c')
  let v := IsStronglyCocartesian.map M f (F.map α) (g := 𝟙 s) (Category.comp_id f).symm (c ≫ δ)
  have hu : F.map α ≫ u = F.map γ ≫ c' := IsStronglyCocartesian.fac _ _ _ _ _
  have hv : F.map α ≫ v = c ≫ δ := IsStronglyCocartesian.fac _ _ _ _ _
  rw [← hu, ← hv]
  have hd := hd'.isHomLift
  have hQb : Q.obj b = s := IsHomLift.codomain_eq Q f α
  have heb : Q.IsHomLift (𝟙 s) (e.app b).hom := hQb ▸ he b
  have hE' : ∀ n : F.obj b ⟶ y', M.IsHomLift (𝟙 s) n → Q.IsHomLift (𝟙 s) (E.map n ≫ d') := by
    intro n hn
    subst hE
    have := isHomLift_map_of_comp E Q (𝟙 s) n
    simpa using (inferInstance : Q.IsHomLift (𝟙 s ≫ 𝟙 s) (E.map n ≫ d'))
  have hα' : ∀ n : F.obj b ⟶ y', α ≫ (e.app b).inv ≫ E.map n ≫ d' =
      (e.app a).inv ≫ E.map (F.map α ≫ n) ≫ d' := fun n => by
    have := e.inv.naturality α
    simp only [Functor.id_map] at this
    change α ≫ e.inv.app b ≫ _ = e.inv.app a ≫ _
    rw [reassoc_of% this, E.map_comp, Category.assoc]
  have key : E.map u ≫ d' = E.map v ≫ d' := by
    have := hE' u inferInstance
    have := hE' v inferInstance
    have h₃ : Q.IsHomLift (𝟙 s) ((e.app b).inv ≫ E.map u ≫ d') := by
      simpa using (inferInstance : Q.IsHomLift (𝟙 s ≫ 𝟙 s) ((e.app b).inv ≫ E.map u ≫ d'))
    have h₄ : Q.IsHomLift (𝟙 s) ((e.app b).inv ≫ E.map v ≫ d') := by
      simpa using (inferInstance : Q.IsHomLift (𝟙 s ≫ 𝟙 s) ((e.app b).inv ≫ E.map v ≫ d'))
    refine (cancel_epi (e.app b).inv).1 (IsStronglyCocartesian.ext Q f α (𝟙 s) ?_)
    rw [hα', hα', hu, hv, E.map_comp, E.map_comp, Category.assoc, Category.assoc, hc', h,
      reassoc_of% hc]
    exact congrArg ((e.app a).inv ≫ ·) (e.hom.naturality γ)
  exact congrArg (F.map α ≫ ·) ((hd'.existsUnique _ (hE' v inferInstance)).unique
    ⟨inferInstance, key⟩ ⟨inferInstance, rfl⟩)

variable (hk : ∀ ⦃r s : 𝒮⦄ (f : r ⟶ s) a, KeepsAt Q M F f a) (hQ : HasLifts Q)
  (hS : S ⋙ Q = P) (σ : S ⋙ F ⟶ T) (hσ : ∀ x, IsFinalFrom Q M F (P.obj x) (σ.app x))

include hk hQ hS σ hσ

/-- **Kept arrows from cofree ones.** -/
theorem KeepsAt.of_cofree (hT : T ⋙ M = P) {x y : 𝒳} (φ : x ⟶ y) [P.IsStronglyCocartesian f φ]
    {a a' : 𝒴} {d : E.obj (T.obj x) ⟶ a} {d' : E.obj (T.obj y) ⟶ a'} (hd : IsCofree Q M E r d)
    (hd' : IsCofree Q M E s d') (γ : a ⟶ a') [Q.IsStronglyCocartesian f γ]
    (h : E.map (T.map φ) ≫ d' = d ≫ γ) : KeepsAt P Q S f x := by
  obtain ⟨c, hc, hcd⟩ := hd.exists_isFinalFrom hF hE e he
  obtain ⟨c', hc', hcd'⟩ := hd'.exists_isFinalFrom hF hE e he
  have := hc.isHomLift
  have := hc'.isHomLift
  have : M.IsHomLift f (T.map φ) := by
    subst hT
    exact isHomLift_map_of_comp T M f φ
  exact .of_final hF hk hQ hS σ hσ φ hc hc' γ
    (hd'.map_comp_eq (f := f) hF hE e he hk hQ hcd hcd' γ (T.map φ) h)

end

end SatakeTheory

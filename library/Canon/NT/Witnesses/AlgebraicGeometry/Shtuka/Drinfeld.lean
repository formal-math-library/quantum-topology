import Canon.AlgebraicGeometry.Shtuka.Drinfeld
import Canon.AlgebraicGeometry.Shtuka.Drinfeld.Sanity
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Extensive

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  AlgebraicGeometry.ShtukaSanity

namespace NT.Witnesses.AlgebraicGeometry.Shtuka.Drinfeld

variable {p : ℕ} [Fact p.Prime]

/-- The affine line `𝔸¹_{𝔽_p} = Spec 𝔽_p[T]` has characteristic `p`. -/
theorem affineLine_natCast_eq_zero :
    (p : Γ(Spec (CommRingCat.of (Polynomial (ZMod p))), ⊤)) = 0 :=
  spec_natCast_eq_zero _ (by rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero])

omit [Fact p.Prime] in
/-- The point `Spec 𝔽_p` has characteristic `p`. -/
theorem point_natCast_eq_zero : (p : Γ(Spec (CommRingCat.of (ZMod p)), ⊤)) = 0 :=
  spec_natCast_eq_zero _ (ZMod.natCast_self p)

/-- The absolute Frobenius is natural, `F_Y ≫ g = g ≫ F_X`. -/
theorem absoluteFrobenius_comp {X Y : Scheme.{u}} (g : Y ⟶ X) (hX : (p : Γ(X, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0) :
    Y.absoluteFrobenius p hY ≫ g = g ≫ X.absoluteFrobenius p hX := by
  refine Scheme.Hom.ext rfl fun U => ?_
  ext s
  change (Y.presheaf.map (𝟙 _)) (g.app U s ^ p) = g.app U (s ^ p)
  rw [map_pow, map_pow, Y.presheaf.map_id]
  rfl

/-- The partial Frobenii commute. -/
theorem partialFrobenius_comm {n : ℕ} (Xs : Fin n → Scheme.{u})
    (hXs : ∀ i, (p : Γ(Xs i, ⊤)) = 0) (i j : Fin n) :
    Scheme.partialFrobenius p Xs hXs i ≫ Scheme.partialFrobenius p Xs hXs j =
      Scheme.partialFrobenius p Xs hXs j ≫ Scheme.partialFrobenius p Xs hXs i := by
  unfold Scheme.partialFrobenius
  rw [Limits.Pi.map_comp_map, Limits.Pi.map_comp_map]
  congr 1
  funext l
  by_cases hij : i = j
  · rw [hij]
  by_cases hi : l = i
  · rw [hi, Function.update_self, Function.update_of_ne hij, Category.comp_id,
      Category.id_comp]
  by_cases hj : l = j
  · rw [hj, Function.update_self, Function.update_of_ne (Ne.symm hij), Category.comp_id,
      Category.id_comp]
  rw [Function.update_of_ne hi, Function.update_of_ne hj]

/-- The `j`-th coordinate of a product of `Pi.mulSingle`s counts the occurrences of `j`. -/
theorem mulSingle_list_prod {n : ℕ} {M : Fin n → Type*} [∀ j, Monoid (M j)] (a : ∀ j, M j)
    (L : List (Fin n)) (j : Fin n) :
    (L.map fun i => Pi.mulSingle i (a i)).prod j = a j ^ L.count j := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil, Pi.one_apply, List.count_nil, pow_zero]
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih, List.count_cons]
    by_cases hx : x = j
    · subst hx
      simp only [Pi.mulSingle_eq_same, BEq.rfl, ↓reduceIte, pow_succ']
    · simp only [ne_eq, hx, not_false_eq_true, Pi.mulSingle_eq_of_ne', one_mul, beq_iff_eq,
        ↓reduceIte, add_zero]

/-- The product of all partial Frobenii of `X_1 × ⋯ × X_n` is the absolute Frobenius of
the product. -/
theorem partialFrobenius_prod {n : ℕ} (Xs : Fin n → Scheme.{u})
    (hXs : ∀ i, (p : Γ(Xs i, ⊤)) = 0) (h : (p : Γ(∏ᶜ Xs, ⊤)) = 0) :
    (List.ofFn (α := End (∏ᶜ Xs)) fun i => Scheme.partialFrobenius p Xs hXs i).prod =
      (∏ᶜ Xs).absoluteFrobenius p h := by
  let M : (∀ j, End (Xs j)) →* End (∏ᶜ Xs) :=
    { toFun := fun a => Limits.Pi.map a
      map_one' := Limits.Pi.hom_ext _ _ fun _ => by
        simp only [Pi.map_π, Pi.one_apply, End.one_def, Category.comp_id, Category.id_comp]
      map_mul' := fun a b => Limits.Pi.hom_ext _ _ fun _ => by
        simp only [Pi.map_π, Pi.mul_apply, End.mul_def, Category.assoc, Pi.map_π_assoc] }
  let a : ∀ j, End (Xs j) := fun j => (Xs j).absoluteFrobenius p (hXs j)
  have e : ∀ i, (Scheme.partialFrobenius p Xs hXs i : End (∏ᶜ Xs)) =
      M (Pi.mulSingle i (a i)) := fun _ => rfl
  have ha : (List.ofFn fun i => Pi.mulSingle i (a i)).prod = a := by
    funext j
    rw [List.ofFn_eq_map, mulSingle_list_prod,
      List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange j), pow_one]
  simp_rw [e]
  rw [show (List.ofFn fun i => M (Pi.mulSingle i (a i))) =
      (List.ofFn fun i => Pi.mulSingle i (a i)).map M by rw [List.map_ofFn]; rfl]
  rw [← map_list_prod, ha]
  refine Limits.Pi.hom_ext _ _ fun j => ?_
  change Limits.Pi.map a ≫ _ = _
  rw [Limits.Pi.map_π, absoluteFrobenius_comp]

instance : Nonempty ↥(pt p) := ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (ZMod p))⟩

/-- The projection `Spec 𝔽_p × 𝔸¹ ⟶ 𝔸¹` is injective on points. -/
theorem snd_injective : Function.Injective (prod.snd : pt p ⨯ A1 p ⟶ A1 p) := by
  intro a b h
  have := congrArg (inv (prod.snd : pt p ⨯ A1 p ⟶ A1 p)) h
  rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id] at this

/-- The only point of `𝔸¹_{𝔽_p}` whose prime contains `T` is `T = 0`. -/
theorem eq_evalPt_zero (z : pt p) (x : A1 p)
    (hx : Polynomial.X ∈ (show PrimeSpectrum (Polynomial (ZMod p)) from x).asIdeal) :
    evalPt p 0 z = x := by
  have hmax : (RingHom.ker (Polynomial.evalRingHom (0 : ZMod p))).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun a => ⟨Polynomial.C a, by simp⟩
  have hz : (show PrimeSpectrum (Polynomial (ZMod p)) from evalPt p 0 z).asIdeal =
      RingHom.ker (Polynomial.evalRingHom (0 : ZMod p)) := by
    change Ideal.comap (Polynomial.evalRingHom 0) z.asIdeal = _
    rw [pt_asIdeal]
    rfl
  have hle : RingHom.ker (Polynomial.evalRingHom (0 : ZMod p)) ≤
      (show PrimeSpectrum (Polynomial (ZMod p)) from x).asIdeal := by
    rw [Polynomial.ker_evalRingHom, map_zero, sub_zero, Ideal.span_le,
      Set.singleton_subset_iff]
    exact hx
  exact PrimeSpectrum.ext (hz.trans (hmax.eq_of_le x.isPrime.ne_top hle))

variable (p) in
/-- The elementary rank-one shtuka `(𝒪, T·can)` over `Spec 𝔽_p` on `𝔸¹_{𝔽_p}` with its one
leg at `T = 0`: `φ` is an isomorphism off the graph of the point `T = 0`. -/
noncomputable def elementaryShtukaWithLeg :
    Shtuka.WithLegs p (A1 p) 1 (pt p) pt_natCast_eq_zero 1 where
  toShtuka := elementaryShtuka p
  legs _ := evalPt p 0
  isDefinedAt_of_notMem y hy := by
    refine ⟨_, rfl, ?_⟩
    change y ∈ domT p
    rw [mem_basicOpen_coordT]
    intro hX
    obtain z : pt p := Classical.arbitrary _
    refine hy 0 ⟨z, snd_injective ?_⟩
    rw [← Scheme.Hom.comp_apply, prod.lift_snd]
    exact eq_evalPt_zero z _ hX

variable (p) in
/-- The plane `𝔸¹ × 𝔸¹` as the product of the family `fun _ : Fin 2 => 𝔸¹`. -/
noncomputable abbrev A1s : Fin 2 → Scheme.{0} := fun _ => A1 p

variable (p) in
/-- The split double cover `V = 𝔸² ⨿ 𝔸²` of `𝔸²`. -/
noncomputable abbrev dbl : Scheme.{0} := ∐ fun _ : Fin 2 => ∏ᶜ A1s p

variable (p) in
/-- The covering map `V = 𝔸² ⨿ 𝔸² ⟶ 𝔸²` (the codiagonal). -/
noncomputable abbrev codiag : dbl p ⟶ ∏ᶜ A1s p := Sigma.desc fun _ => 𝟙 _

instance : Etale (codiag p) :=
  haveI : IsZariskiLocalAtSource @Etale.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  IsZariskiLocalAtSource.sigmaDesc fun _ => inferInstance

variable (p) in
/-- `φ_i` on the double cover: `F_i` on each sheet, followed by swapping the sheets. -/
noncomputable def swapFrob (i : Fin 2) : dbl p ⟶ dbl p :=
  Sigma.desc fun k => Scheme.partialFrobenius p (A1s p) (fun _ => affineLine_natCast_eq_zero) i ≫
    Sigma.ι (fun _ : Fin 2 => ∏ᶜ A1s p) k.rev

@[reassoc (attr := simp)]
theorem ι_swapFrob (i k : Fin 2) :
    Sigma.ι (fun _ : Fin 2 => ∏ᶜ A1s p) k ≫ swapFrob p i =
      Scheme.partialFrobenius p (A1s p) (fun _ => affineLine_natCast_eq_zero) i ≫
        Sigma.ι (fun _ : Fin 2 => ∏ᶜ A1s p) k.rev := by
  simp [swapFrob]

variable (p) in
/-- The swap of the two sheets. -/
noncomputable def swapSheets : dbl p ⟶ dbl p :=
  Sigma.desc fun k => Sigma.ι (fun _ : Fin 2 => ∏ᶜ A1s p) k.rev

instance : IsIso (swapSheets p) :=
  ⟨swapSheets p, by ext; simp [swapSheets], by ext; simp [swapSheets]⟩

/-- Each `φ_i` makes a cartesian square over the partial Frobenius `F_i`. -/
theorem isPullback_swapFrob (i : Fin 2) :
    IsPullback (swapFrob p i) (codiag p) (codiag p)
      (Scheme.partialFrobenius p (A1s p) (fun _ => affineLine_natCast_eq_zero) i) := by
  set F := Scheme.partialFrobenius p (A1s p) (fun _ => affineLine_natCast_eq_zero) i
  have h := IsUniversalColimit.isPullback_of_isColimit_right
    (FinitaryPreExtensive.isUniversal_finiteCoproducts
      (coproductIsCoproduct fun _ : Fin 2 => ∏ᶜ A1s p))
    (fun _ => 𝟙 _) (codiag p) F (fun _ => F) (fun _ => 𝟙 _)
    (fun _ => IsPullback.id_vert F) (coproductIsCoproduct _) (fun _ => by simp)
  have e1 : Cofan.IsColimit.desc (coproductIsCoproduct fun _ : Fin 2 => ∏ᶜ A1s p)
      (fun k => F ≫ (Cofan.mk _ (Sigma.ι fun _ : Fin 2 => ∏ᶜ A1s p)).inj k) =
      Sigma.desc fun k => F ≫ Sigma.ι (fun _ : Fin 2 => ∏ᶜ A1s p) k := by
    refine Sigma.hom_ext _ _ fun k => ?_
    simp [Cofan.IsColimit.desc, coproductIsCoproduct]
  have e2 : Cofan.IsColimit.desc (coproductIsCoproduct fun _ : Fin 2 => ∏ᶜ A1s p)
      (fun _ => 𝟙 (∏ᶜ A1s p)) = codiag p := by
    refine Sigma.hom_ext _ _ fun k => ?_
    simp [Cofan.IsColimit.desc, coproductIsCoproduct]
  rw [e1, e2] at h
  have hs : IsPullback (swapSheets p) (codiag p) (codiag p) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by ext; simp [swapSheets]⟩
  have := hs.paste_horiz h
  rw [Category.id_comp] at this
  have e3 : swapFrob p i = swapSheets p ≫
      Sigma.desc fun k => F ≫ Sigma.ι (fun _ : Fin 2 => ∏ᶜ A1s p) k := by
    refine Sigma.hom_ext _ _ fun k => ?_
    simp [swapSheets, swapFrob, F]
  rw [e3]
  exact this

/-- The absolute Frobenius of `V` is `F_{𝔸²}` on each sheet. -/
theorem ι_absoluteFrobenius_dbl (k : Fin 2) (h : (p : Γ(dbl p, ⊤)) = 0)
    (h' : (p : Γ(∏ᶜ A1s p, ⊤)) = 0) :
    Sigma.ι (fun _ : Fin 2 => ∏ᶜ A1s p) k ≫ (dbl p).absoluteFrobenius p h =
      (∏ᶜ A1s p).absoluteFrobenius p h' ≫ Sigma.ι (fun _ : Fin 2 => ∏ᶜ A1s p) k :=
  (absoluteFrobenius_comp _ _ _).symm

/-- The split double cover `𝔸² ⨿ 𝔸² ⟶ 𝔸²` of the plane over `𝔽_p`, with the partial
Frobenii `φ_i = swap ∘ (F_i ⨿ F_i)`: each `φ_i` exchanges the two sheets, so the system is not
the pullback of the trivial one (the associated `π₁(U²/p.Fr.)`-set is the two-element set with
each partial Frobenius acting by the transposition). -/
noncomputable def swapPartialFrobeniusSystem :
    Scheme.PartialFrobeniusSystem (p := p) (A1s p) (fun _ => affineLine_natCast_eq_zero)
      (codiag p) where
  φ := swapFrob p
  isPullback := isPullback_swapFrob
  comm i j := by
    ext k
    simp only [ι_swapFrob_assoc, ι_swapFrob, Fin.rev_rev]
    rw [← Category.assoc, partialFrobenius_comm, Category.assoc]
  prod_eq := by
    have hP : (p : Γ(∏ᶜ A1s p, ⊤)) = 0 := by
      rw [← map_natCast (Pi.π (A1s p) 0).appTop.hom, affineLine_natCast_eq_zero, map_zero]
    refine Sigma.hom_ext _ _ fun k => ?_
    rw [ι_absoluteFrobenius_dbl k _ hP,
      ← partialFrobenius_prod (A1s p) (fun _ => affineLine_natCast_eq_zero) hP]
    simp [List.ofFn_succ, End.mul_def]

/-- The elementary shtuka over `Spec 𝔽₂` on `𝔸¹_{𝔽₂}` with its one leg at `T = 0`. -/
noncomputable def elementaryShtukaWithLegTwo := elementaryShtukaWithLeg 2

/-- The split double cover of `𝔸²_{𝔽₂}` with sheet-swapping partial Frobenii. -/
noncomputable def swapPartialFrobeniusSystemTwo := swapPartialFrobeniusSystem (p := 2)

variable (p) in
/-- The trivial rank-`n` shtuka `(𝒪^n, can)` over `S` on `X`, given that `⊤` is
schematically dense (`φ` is the canonical `(Frob × 1)^*𝒪^n ≅ 𝒪^n` on all of `S × X`). -/
noncomputable def trivialShtukaOf (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)
    (h : (S ⨯ X).IsSchematicallyDense ⊤) : Shtuka p X n S hS where
  E := SheafOfModules.free (ULift.{u} (Fin n))
  isVectorBundleOfRank := isVectorBundleOfRank_free _ n
  φ := Quotient.mk _ ⟨⊤, h, (restrictFunctor (⊤ : (S ⨯ X).Opens).ι).mapIso
    (pullbackFreeIso (S.frobeniusProdId p hS X) (ULift.{u} (Fin n)))⟩
  isFiberwiseDense := ⟨_, rfl, fun s => by simp⟩

theorem trivialShtukaOf_φ_iso_hom {S X : Scheme.{u}} {hS : (p : Γ(S, ⊤)) = 0} {n : ℕ}
    {h : (S ⨯ X).IsSchematicallyDense ⊤} :
    Eq (trivialShtukaOf p S X hS n h).φ
      (Quotient.mk _ ⟨⊤, h, (restrictFunctor (⊤ : (S ⨯ X).Opens).ι).mapIso
        (pullbackFreeIso (S.frobeniusProdId p hS X) (ULift.{u} (Fin n)))⟩) := rfl

/-- `S × N` lies in the domain `⊤` of the trivial `φ`. -/
noncomputable def topLiftOf {S X N : Scheme.{u}} (ι : N ⟶ X) :
    S ⨯ N ⟶ (⊤ : (S ⨯ X).Opens).toScheme :=
  IsOpenImmersion.lift (Scheme.Opens.ι ⊤) (prod.map (𝟙 S) ι)
    (by rw [Scheme.Opens.range_ι]; exact Set.subset_univ _)

theorem topLiftOf_ι {S X N : Scheme.{u}} (ι : N ⟶ X) :
    topLiftOf (S := S) ι ≫ Scheme.Opens.ι ⊤ = prod.map (𝟙 S) ι :=
  IsOpenImmersion.lift_fac _ _ _

/-- The whole scheme is schematically dense in itself. -/
theorem isSchematicallyDense_univ (Y : Scheme.{u}) : Y.IsSchematicallyDense ⊤ := by
  intro V
  have key : ∀ (W : Y.Opens) (h : W ≤ V), W = V →
      Function.Injective (Y.presheaf.map (homOfLE h).op) := by
    intro W h e
    subst e
    intro s t hst
    rw [show (homOfLE h).op = 𝟙 _ from rfl, Y.presheaf.map_id] at hst
    exact hst
  exact key _ inf_le_right (top_inf_eq V)

variable (p) in
/-- The trivial rank-one shtuka `(𝒪, can)` over `Spec 𝔽_p` on `𝔸¹_{𝔽_p}`. -/
noncomputable def trivialShtuka : Shtuka p (A1 p) 1 (pt p) pt_natCast_eq_zero :=
  trivialShtukaOf p (pt p) (A1 p) pt_natCast_eq_zero 1 (isSchematicallyDense_univ _)

instance : IsClosedImmersion (evalPt p 0) :=
  IsClosedImmersion.spec_of_surjective _ fun a => ⟨Polynomial.C a, by simp⟩

/-- `j = 1 × ι` commutes with `Frob_S × 1`. -/
theorem frobeniusProdId_comm (S : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) {X N : Scheme.{u}}
    (ι : N ⟶ X) : prod.map (𝟙 S) ι ≫ S.frobeniusProdId p hS X =
      S.frobeniusProdId p hS N ≫ prod.map (𝟙 S) ι := by
  ext <;> simp [Scheme.frobeniusProdId]

/-- Conjugating `G.map f` by a natural isomorphism `F ≅ G` gives `F.map f`. -/
theorem natIso_conj_comp {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (e : F ≅ G)
    {M N : C} (f : M ⟶ N) {P : D} (g : F.obj N ⟶ P) :
    (e.app M).hom ≫ G.map f ≫ (e.app N).inv ≫ g = F.map f ≫ g := by
  simp

/-- Two composites agree when both are compatible with three natural isomorphisms. -/
theorem compat_comp {C D : Type*} [Category C] [Category D] {F₁ F₂ F₃ F₄ : C ⥤ D}
    (a : F₁ ≅ F₂) (b : F₂ ≅ F₃) (c : F₃ ≅ F₄) (M : C) {A A' B : D}
    (x : F₁.obj M ⟶ A) (y : A ⟶ B) (z : F₄.obj M ⟶ A') (w : A' ⟶ B)
    (u : F₂.obj M ⟶ B) (v : F₃.obj M ⟶ B) (ha : a.inv.app M ≫ x ≫ y = u)
    (hb : b.hom.app M ≫ v = u) (hc : c.hom.app M ≫ z ≫ w = v) :
    x ≫ y = ((a ≪≫ b ≪≫ c).app M).hom ≫ z ≫ w := by
  simp only [Iso.app_hom, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  rw [hc, hb, ← ha, Iso.hom_inv_id_app_assoc]

/-- The underlying morphism of a composite of four isomorphisms. -/
theorem iso_comp_hom {C : Type*} [Category C] {A B D E F : C} (a : A ≅ B) (m : B ≅ D)
    (b : D ≅ E) (s : E ≅ F) :
    ((a ≪≫ m ≪≫ b) ≪≫ s).hom = a.hom ≫ m.hom ≫ b.hom ≫ s.hom := by
  simp only [Iso.trans_hom, Category.assoc]

/-- The compatibility field of the canonical level structure on the trivial shtuka,
stated on `𝒪^n` and the canonical `φ` directly. -/
theorem trivialCompat (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ) {N : Scheme.{u}}
    (ι : N ⟶ X) (lift : S ⨯ N ⟶ (⊤ : (S ⨯ X).Opens).toScheme)
    (hl : lift ≫ (⊤ : (S ⨯ X).Opens).ι = prod.map (𝟙 S) ι) :
    ((pullbackCongr hl.symm ≪≫ (pullbackComp lift (⊤ : (S ⨯ X).Opens).ι).symm ≪≫
        Functor.isoWhiskerRight (restrictFunctorIsoPullback (⊤ : (S ⨯ X).Opens).ι).symm
          (Scheme.Modules.pullback lift)).app
        ((Scheme.Modules.pullback (S.frobeniusProdId p hS X)).obj
          (SheafOfModules.free (ULift.{u} (Fin n))))).hom ≫
      (Scheme.Modules.pullback lift).map ((restrictFunctor (⊤ : (S ⨯ X).Opens).ι).map
        (pullbackFreeIso (S.frobeniusProdId p hS X) (ULift.{u} (Fin n))).hom) ≫
      ((pullbackCongr hl.symm ≪≫ (pullbackComp lift (⊤ : (S ⨯ X).Opens).ι).symm ≪≫
        Functor.isoWhiskerRight (restrictFunctorIsoPullback (⊤ : (S ⨯ X).Opens).ι).symm
          (Scheme.Modules.pullback lift)).app
          (SheafOfModules.free (ULift.{u} (Fin n)))).inv ≫
      (pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n))).hom =
    ((pullbackComp (prod.map (𝟙 S) ι) (S.frobeniusProdId p hS X) ≪≫
        pullbackCongr (by ext <;> simp [Scheme.frobeniusProdId]) ≪≫
        (pullbackComp (S.frobeniusProdId p hS N) (prod.map (𝟙 S) ι)).symm).app
          (SheafOfModules.free (ULift.{u} (Fin n)))).hom ≫
      (Scheme.Modules.pullback (S.frobeniusProdId p hS N)).map
        (pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n))).hom ≫
      (pullbackFreeIso (S.frobeniusProdId p hS N) (ULift.{u} (Fin n))).hom :=
  (natIso_conj_comp (pullbackCongr hl.symm ≪≫ (pullbackComp lift (⊤ : (S ⨯ X).Opens).ι).symm ≪≫
      Functor.isoWhiskerRight (restrictFunctorIsoPullback (⊤ : (S ⨯ X).Opens).ι).symm
        (Scheme.Modules.pullback lift))
    (pullbackFreeIso (S.frobeniusProdId p hS X) (ULift.{u} (Fin n))).hom
    (pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n))).hom).trans
  (compat_comp (pullbackComp (prod.map (𝟙 S) ι) (S.frobeniusProdId p hS X))
    (pullbackCongr (frobeniusProdId_comm S hS ι))
    (pullbackComp (S.frobeniusProdId p hS N) (prod.map (𝟙 S) ι)).symm
    (SheafOfModules.free (ULift.{u} (Fin n)))
    ((Scheme.Modules.pullback (prod.map (𝟙 S) ι)).map
      (pullbackFreeIso (S.frobeniusProdId p hS X) (ULift.{u} (Fin n))).hom)
    (pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n))).hom
    ((Scheme.Modules.pullback (S.frobeniusProdId p hS N)).map
      (pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n))).hom)
    (pullbackFreeIso (S.frobeniusProdId p hS N) (ULift.{u} (Fin n))).hom
    (pullbackFreeIso (prod.map (𝟙 S) ι ≫ S.frobeniusProdId p hS X) (ULift.{u} (Fin n))).hom
    (pullbackFreeIso (S.frobeniusProdId p hS N ≫ prod.map (𝟙 S) ι) (ULift.{u} (Fin n))).hom
    (by first
      | exact inv_pullbackFreeIso_comp _ _ _
      | exact (inv_pullbackFreeIso_comp _ _ _).symm)
    (by first
      | exact pullbackCongr_pullbackFreeIso (frobeniusProdId_comm S hS ι) _
      | exact (pullbackCongr_pullbackFreeIso (frobeniusProdId_comm S hS ι) _).symm)
    (by first
      | exact inv_pullbackFreeIso_comp _ _ _
      | exact (inv_pullbackFreeIso_comp _ _ _).symm))

/-- The representative of the trivial `φ` on all of `S × X`. -/
noncomputable abbrev trivialPartialIso (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)
    (h : (S ⨯ X).IsSchematicallyDense ⊤) :
    ComplementaryLemmas.PartialIso
      ((Scheme.Modules.pullback (S.frobeniusProdId p hS X)).obj
        (SheafOfModules.free (ULift.{u} (Fin n))))
      (SheafOfModules.free (ULift.{u} (Fin n))) :=
  ⟨⊤, h, (restrictFunctor (⊤ : (S ⨯ X).Opens).ι).mapIso
    (pullbackFreeIso (S.frobeniusProdId p hS X) (ULift.{u} (Fin n)))⟩

/-- `trivialCompat` as an equality of isomorphisms. -/
theorem trivialCompatIso (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)
    (h : (S ⨯ X).IsSchematicallyDense ⊤) {N : Scheme.{u}} (ι : N ⟶ X)
    (hr : Set.range (prod.map (𝟙 S) ι) ⊆ Set.range (trivialPartialIso S X hS n h).dom.ι) :
    (trivialPartialIso S X hS n h).pullbackIso (prod.map (𝟙 S) ι) hr ≪≫
      pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n)) =
    ComplementaryLemmas.pullbackFrobeniusIso p S hS ι (SheafOfModules.free (ULift.{u} (Fin n))) ≪≫
      (Scheme.Modules.pullback (S.frobeniusProdId p hS N)).mapIso
        (pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n))) ≪≫
      pullbackFreeIso (S.frobeniusProdId p hS N) (ULift.{u} (Fin n)) := by
  refine Iso.ext (Eq.trans ?_ (trivialCompat S X hS n ι (topLiftOf ι) (topLiftOf_ι ι)))
  first
    | exact iso_comp_hom _ _ _ _
    | simp [ComplementaryLemmas.PartialIso.pullbackIso, topLiftOf]

variable (p) in
/-- The canonical level-`N` structure `ψ = can : j^*𝒪^n ≅ 𝒪^n` on the trivial shtuka,
for any `S`, `X` and closed subscheme `ι : N ⟶ X`. -/
noncomputable def trivialLevelStructureOf (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)
    (h : (S ⨯ X).IsSchematicallyDense ⊤) {N : Scheme.{u}} (ι : N ⟶ X) [IsClosedImmersion ι] :
    (trivialShtukaOf p S X hS n h).LevelStructure ι where
  ψ := pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n))
  compat :=
    have hr : Set.range (prod.map (𝟙 S) ι) ⊆
        Set.range (trivialPartialIso S X hS n h).dom.ι := by
      rw [Scheme.Opens.range_ι]
      exact Set.subset_univ _
    ⟨trivialPartialIso S X hS n h, rfl, hr, trivialCompatIso S X hS n h ι hr⟩

variable (p) in
/-- The canonical level structure at the closed point `T = 0` on the trivial rank-one shtuka
`(𝒪, can)` over `Spec 𝔽_p` on `𝔸¹_{𝔽_p}`: `ψ = can : j^*𝒪 ≅ 𝒪` on `Spec 𝔽_p × {T = 0}`. -/
noncomputable def trivialLevelStructure : (trivialShtuka p).LevelStructure (evalPt p 0) :=
  trivialLevelStructureOf p (pt p) (A1 p) pt_natCast_eq_zero 1
    (isSchematicallyDense_univ _) (evalPt p 0)

/-- The canonical level structure at `T = 0` on the trivial shtuka over `Spec 𝔽₂` on
`𝔸¹_{𝔽₂}`. -/
noncomputable def trivialLevelStructureTwo : (trivialShtuka 2).LevelStructure (evalPt 2 0) :=
  trivialLevelStructure 2

/-- The level structure at `T = 1` on the elementary shtuka over `Spec 𝔽₂` on `𝔸¹_{𝔽₂}`, whose
leg is at `T = 0`. -/
noncomputable def elementaryLevelStructureTwo :
    (elementaryShtuka 2).LevelStructure (evalPt 2 1) :=
  elementaryLevelStructure 2

end NT.Witnesses.AlgebraicGeometry.Shtuka.Drinfeld

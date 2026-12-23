import Canon.Lemmas.MainEquivalence.DirectImage.Complement
import Canon.Lemmas.MainEquivalence.LineImages.HasDirectImage

/-!
# Direct images of a part as a right adjoint

Let `P` be inverse image to a completion, `j` restriction to a part of it, and `R` the direct image
of the part, given by universal arrows to inverse images. If these are complements in the sense of
`CategoryTheory.Functor.IsComplement`, as for the affine line in the projective line, and if `R`
takes the inverse image of `N` to `F N` for an equivalence `F`, then `R` is the right adjoint of
inverse image to the part, followed by `F`.

## Main results

* `CategoryTheory.Functor.isComplement_of_equivalence`,
  `CategoryTheory.Functor.exists_adjunction_of_equivalence`: equivalent categories.
* `CategoryTheory.ObjectProperty.HasDirectImage.nonempty_iso_comp`: the right adjoint.
-/

open CategoryTheory.Functor (whiskerRight isoWhiskerRight isoWhiskerLeft)

namespace CategoryTheory

open Limits SatakeTheory.OneLabel

section Equivalence

variable {P B P' B' : Type*} [Category* P] [Category* B] [Category* P'] [Category* B'] {q : B ⥤ P}
  {q' : B' ⥤ P'} {K : P' ⥤ P} {U : B' ⥤ B} [K.IsEquivalence] [U.IsEquivalence] (e : q' ⋙ K ≅ U ⋙ q)

include e

/-- **Right adjoints in equivalent categories.** -/
theorem Functor.exists_adjunction_of_equivalence {ρ : P' ⥤ B'} (adj : q' ⊣ ρ) :
    ∃ σ, Nonempty (q ⊣ σ) ∧ Nonempty (K ⋙ σ ≅ ρ ⋙ U) :=
  ⟨K.inv ⋙ ρ ⋙ U, ⟨((U.asEquivalence.symm.toAdjunction.comp adj).comp
    K.asEquivalence.toAdjunction).ofNatIsoLeft (isoWhiskerLeft U.inv e ≪≫
      isoWhiskerRight U.asEquivalence.counitIso q)⟩,
    ⟨isoWhiskerRight K.asEquivalence.unitIso.symm (ρ ⋙ U)⟩⟩

/-- Right adjoints of the other one of two equivalent functors. -/
theorem Functor.exists_adjunction_of_equivalence_symm {σ : P ⥤ B} (adj : q ⊣ σ) :
    ∃ ρ, Nonempty (q' ⊣ ρ) ∧ Nonempty (ρ ⋙ U ≅ K ⋙ σ) :=
  ⟨K ⋙ σ ⋙ U.inv, ⟨((U.asEquivalence.toAdjunction.comp adj).comp
    K.asEquivalence.symm.toAdjunction).ofNatIsoLeft (isoWhiskerRight e.symm K.inv ≪≫
      isoWhiskerLeft q' K.asEquivalence.unitIso.symm)⟩,
    ⟨isoWhiskerLeft (K ⋙ σ) U.asEquivalence.counitIso⟩⟩

/-- **Complements in equivalent categories.** -/
theorem Functor.isComplement_of_equivalence [Preadditive P] [Preadditive P'] [K.Additive]
    (h : ∀ {F N} (c : F ⟶ q'.obj N), q'.IsUniversalArrowTo c → q'.IsComplement c) {F : P} {N : B}
    {c : F ⟶ q.obj N} (hc : q.IsUniversalArrowTo c) : q.IsComplement c := by
  let f := K.objObjPreimageIso F
  let n := U.objObjPreimageIso N
  obtain ⟨c', hc'⟩ := K.map_surjective (f.hom ≫ c ≫ q.map n.inv ≫ e.inv.app _)
  have h₁ : K.map c' ≫ e.hom.app _ ≫ q.map n.hom = f.hom ≫ c := by
    rw [hc']
    simp [← Functor.map_comp]
  have h₂ : q'.IsUniversalArrowTo c' := by
    rw [← Functor.IsUniversalArrowTo.map_equivalence_iff e,
      ← Functor.IsUniversalArrowTo.postcomp_iff n.hom, Category.assoc, h₁]
    exact (Functor.IsUniversalArrowTo.precomp_iff f.hom c).2 hc
  intro W
  let w := U.objObjPreimageIso W
  let v : q.obj W ≅ K.obj (q'.obj (U.objPreimage W)) := q.mapIso w.symm ≪≫ (e.app _).symm
  let K' := Functor.FullyFaithful.ofFullyFaithful K
  let U' := Functor.FullyFaithful.ofFullyFaithful U
  let E := (K'.homEquiv.trans (v.symm.homCongr f)).prodCongr
    (U'.homEquiv.trans (w.homCongr n)) (α₁ := q'.obj (U.objPreimage W) ⟶ K.objPreimage F)
  let E' : (q'.obj (U.objPreimage W) ⟶ q'.obj (U.objPreimage N)) ≃ (q.obj W ⟶ q.obj N) :=
    K'.homEquiv.trans (v.symm.homCongr (e.app _ ≪≫ q.mapIso n))
  refine (Function.Bijective.of_comp_iff _ E.bijective).1 ((iff_of_eq (congrArg
    Function.Bijective (funext fun x => ?_))).1 (E'.bijective.comp (h c' h₂ (U.objPreimage W))))
  have h₃ := e.hom.naturality x.2
  simp only [Functor.comp_map] at h₃
  simp [E, E', K', U', v, h₁, reassoc_of% h₃]

end Equivalence

namespace ObjectProperty.HasDirectImage

variable {S T A : Type*} [Category* S] [Category* T] [Category* A] [Preadditive S] [Preadditive T]
  {V : ObjectProperty T} {P : S ⥤ T} [P.Additive] {i : T ⥤ S} [i.Additive] [(P ⋙ i).Faithful]
  (hi : ∀ M, V M → IsZero (i.obj M))
  (hc : ∀ {M N} (c : M ⟶ P.obj N), V M → P.IsUniversalArrowTo c → P.IsComplement c)

include hi hc

/-- The maps through a universal arrow are those that a section kills. -/
theorem exists_equiv_of_isUniversalArrowTo {M : T} {N : S} {c : M ⟶ P.obj N} (hM : V M)
    (h : P.IsUniversalArrowTo c) (W : S) :
    ∃ e : (P.obj W ⟶ M) ≃ {f : P.obj W ⟶ P.obj N // i.map f = 0}, ∀ x, (e x).1 = x ≫ c := by
  have h₀ := (hi M hM).eq_of_src (i.map c) 0
  refine ⟨.ofBijective (fun x => ⟨x ≫ c, by rw [i.map_comp, h₀, comp_zero]⟩)
    ⟨fun x y hxy => ?_, fun ⟨f, hf⟩ => ?_⟩, fun x => rfl⟩
  · exact congrArg (·.1) ((hc c hM h W).1 (a₁ := (x, 0)) (a₂ := (y, 0))
      (congrArg (· + P.map 0) (congrArg Subtype.val hxy)))
  · obtain ⟨⟨x, y⟩, hx⟩ := (hc c hM h W).2 f
    have hy : y = 0 := (P ⋙ i).map_injective (by
      have := congrArg i.map hx
      simpa [h₀, hf] using this)
    subst hy
    exact ⟨x, Subtype.ext (by simpa using hx)⟩

/-- Two maps over the same map of direct images are seen by inverse images together. -/
theorem bijective_comp_of_comm {M M' N N' : T} {B B' : S} {m : M ⟶ M'} {n : N ⟶ N'} {b : B ⟶ B'}
    {c : M ⟶ P.obj B} {c' : M' ⟶ P.obj B'} {d : N ⟶ P.obj B} {d' : N' ⟶ P.obj B'} (hM : V M)
    (hM' : V M') (hN : V N) (hN' : V N') (hc₁ : P.IsUniversalArrowTo c)
    (hc' : P.IsUniversalArrowTo c') (hd : P.IsUniversalArrowTo d) (hd' : P.IsUniversalArrowTo d')
    (hm : m ≫ c' = c ≫ P.map b) (hn : n ≫ d' = d ≫ P.map b) {W : S}
    (h : Function.Bijective fun x : P.obj W ⟶ M => x ≫ m) :
    Function.Bijective fun x : P.obj W ⟶ N => x ≫ n := by
  obtain ⟨e, he⟩ := exists_equiv_of_isUniversalArrowTo hi hc hM hc₁ W
  obtain ⟨e', he'⟩ := exists_equiv_of_isUniversalArrowTo hi hc hM' hc' W
  obtain ⟨f, hf⟩ := exists_equiv_of_isUniversalArrowTo hi hc hN hd W
  obtain ⟨f', hf'⟩ := exists_equiv_of_isUniversalArrowTo hi hc hN' hd' W
  refine (Function.Bijective.of_comp_iff' (e'.symm.bijective.comp f'.bijective) _).1
    ((iff_of_eq (congrArg Function.Bijective (funext fun x => e'.injective (Subtype.ext ?_)))).1
      (h.comp (e.symm.bijective.comp f.bijective)))
  have h₁ : e.symm (f x) ≫ c = x ≫ d := by rw [← he, e.apply_symm_apply, hf]
  simp [he', hf', hm, hn, reassoc_of% h₁]

/-- **The direct image of a part is the right adjoint of inverse image**, up to an equivalence. -/
theorem nonempty_iso_comp {j : T ⥤ A} {R : A ⥤ S} {F : S ⥤ S} [F.IsEquivalence]
    (h : V.HasDirectImage j P R) (hV : IsEquivalenceOnto j V ⊤)
    (hj : ∀ {X M}, V M → Function.Bijective (j.map : (X ⟶ M) → _)) [(P ⋙ j).Full]
    [(P ⋙ j).Faithful] (θ : (P ⋙ j) ⋙ R ≅ F) {ρ : A ⥤ S} (adj : P ⋙ j ⊣ ρ) :
    Nonempty (R ≅ ρ ⋙ F) := by
  obtain ⟨E, hE, ⟨e⟩⟩ := hV.exists_lift (C := 𝟭 A) fun _ => trivial
  obtain ⟨η, hη⟩ := h.exists_natTrans hE
  let c : E ⟶ R ⋙ P := η ≫ whiskerRight (isoWhiskerRight e R).hom P
  have hc' (K) : P.IsUniversalArrowTo (c.app K) :=
    (Functor.IsUniversalArrowTo.postcomp_iff ((isoWhiskerRight e R).app K).hom _).2 (hη K)
  have key {K K' : A} (κ : K ⟶ K') (W : S) :
      Function.Bijective (fun x : (P ⋙ j).obj W ⟶ K => x ≫ κ) ↔
        Function.Bijective fun x : P.obj W ⟶ E.obj K => x ≫ E.map κ := by
    have b {X K} : Function.Bijective fun x : X ⟶ E.obj K => j.map x ≫ e.hom.app K :=
      ((e.app K).homToEquiv.bijective).comp (hj (hE K))
    rw [← Function.Bijective.of_comp_iff' (b (X := P.obj W) (K := K')),
      ← Function.Bijective.of_comp_iff _ (b (X := P.obj W) (K := K))]
    refine iff_of_eq (congrArg Function.Bijective (funext fun x => ?_))
    have := e.hom.naturality κ
    simp only [Functor.comp_map, Functor.id_map] at this
    simp [this]
  let p := Functor.FullyFaithful.ofFullyFaithful (P ⋙ j)
  -- a map that inverse images do not see has an invertible direct image
  have h₁ {K K' : A} (κ : K ⟶ K')
      (hκ : ∀ W, Function.Bijective (fun x : (P ⋙ j).obj W ⟶ K => x ≫ κ)) : IsIso (R.map κ) := by
    let a (K : A) : R.obj ((P ⋙ j).obj (F.objPreimage (R.obj K))) ≅ R.obj K :=
      θ.app _ ≪≫ F.objObjPreimageIso _
    obtain ⟨n, hn⟩ := F.map_surjective ((F.objObjPreimageIso (R.obj K)).hom ≫ R.map κ ≫
      (F.objObjPreimageIso (R.obj K')).inv)
    have hn' : R.map ((P ⋙ j).map n) ≫ (a K').hom = (a K).hom ≫ R.map κ := by
      have := θ.hom.naturality n
      rw [hn] at this
      simpa [a] using congrArg (· ≫ (F.objObjPreimageIso (R.obj K')).hom) this
    have : IsIso n := isIso_of_yoneda_map_bijective _ fun W => by
      have h₂ := (key ((P ⋙ j).map n) W).2 (bijective_comp_of_comm hi hc (hE K) (hE K') (hE _)
        (hE _) (hc' K) (hc' K')
        ((Functor.IsUniversalArrowTo.postcomp_iff (a K).hom _).2 (hc' _))
        ((Functor.IsUniversalArrowTo.postcomp_iff (a K').hom _).2 (hc' _)) (c.naturality κ)
        (((reassoc_of% c.naturality ((P ⋙ j).map n)) _).trans
          ((congrArg (_ ≫ ·) ((P.map_comp _ _).symm.trans ((congrArg P.map hn').trans
            (P.map_comp _ _)))).trans (Category.assoc _ _ _).symm)) ((key κ W).1 (hκ W)))
      refine (Function.Bijective.of_comp_iff' p.homEquiv.bijective _).1 ((iff_of_eq (congrArg
        Function.Bijective (funext fun x => ?_))).1 (h₂.comp (p.homEquiv (X := W)).bijective))
      exact ((P ⋙ j).map_comp x n).symm
    rw [show R.map κ = (a K).inv ≫ R.map ((P ⋙ j).map n) ≫ (a K').hom by
      rw [hn', Iso.inv_hom_id_assoc]]
    infer_instance
  have (K : A) : IsIso (R.map (adj.counit.app K)) := h₁ _ fun W => by
    refine (iff_of_eq (congrArg Function.Bijective (funext fun x => ?_))).1
      ((adj.homEquiv W K).symm.bijective.comp p.homEquiv.symm.bijective)
    obtain ⟨x, rfl⟩ := (P ⋙ j).map_surjective x
    exact (congrArg (adj.homEquiv W K).symm (p.homEquiv.symm_apply_apply x)).trans
      (adj.homEquiv_counit _ _ _)
  have : IsIso (whiskerRight adj.counit R) := by
    have (K : A) : IsIso ((whiskerRight adj.counit R).app K) := this K
    exact NatIso.isIso_of_isIso_app _
  exact ⟨R.leftUnitor.symm ≪≫ (asIso (whiskerRight adj.counit R)).symm ≪≫ isoWhiskerLeft ρ θ⟩

end ObjectProperty.HasDirectImage

end CategoryTheory

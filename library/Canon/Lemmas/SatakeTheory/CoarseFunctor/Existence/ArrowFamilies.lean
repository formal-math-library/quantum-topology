import Canon.Lemmas.InfinityCat.FreeSections.Reflection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.AdjunctArrows

/-!
# Families of arrows given by one arrow

Let `P` and `Ψ` be families of functors over a base `S`, and let `A` be a functor over `S` with
`A P = Ψ b` for a functor `b`.  An arrow `b F ⟶ G` gives arrows from the values `A (P F)` to `Ψ G`
over `S`.  These are couniversal for `A` if the given arrow is so in each fibre.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_family_of_arrow`: the family and its universal property.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.SegalFibration (mapHo mapHo_comp homotopyHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Categories

variable {C C₁ D D₁ : Type*} [Category* C] [Category* C₁] [Category* D] [Category* D₁] {Φ : C ⥤ D}
  {Φ₁ : C₁ ⥤ D₁} {A : C ⥤ C₁} {a : D ⥤ D₁}

/-- Couniversal arrows may be tested in equivalent categories. -/
theorem bijective_map_comp_of_iso (hΦ : ∀ X Y, Function.Bijective (Φ.map : (X ⟶ Y) → _))
    (hΦ₁ : ∀ X Y, Function.Bijective (Φ₁.map : (X ⟶ Y) → _)) (β : Φ ⋙ a ≅ A ⋙ Φ₁) {V z : C}
    {w : C₁} {κ : A.obj z ⟶ w} (h : Function.Bijective fun g : Φ.obj V ⟶ Φ.obj z =>
      a.map g ≫ β.hom.app z ≫ Φ₁.map κ) :
    Function.Bijective fun g : V ⟶ z => A.map g ≫ κ := by
  refine ((hΦ₁ _ _).of_comp_iff' _).1 ?_
  have key : (Φ₁.map ∘ fun g : V ⟶ z => A.map g ≫ κ) =
      (β.app V).symm.homFromEquiv.symm ∘ (fun g : Φ.obj V ⟶ Φ.obj z =>
        a.map g ≫ β.hom.app z ≫ Φ₁.map κ) ∘ Φ.map := by
    funext g
    have h := β.hom.naturality_assoc g (Φ₁.map κ)
    simp only [Functor.comp_map] at h
    simp [h]
  rw [key]
  exact (Equiv.bijective _).comp (h.comp (hΦ _ _))

end Categories

/-- Couniversal arrows for a composite with equivalences. -/
theorem bijective_mapHo_comp_homotopyHo {M N X Y X' Y' : SSet.{u}} [Quasicategory M]
    [Quasicategory N] [Quasicategory Y] (e : X ≅ X') (e₁ : Y ≅ Y') {f : M ⟶ X} {A : X ⟶ Y}
    {b : M ⟶ N} {ψ : N ⟶ Y} {H : M ⊗ Δ[1] ⟶ Y} (H₀ : ι₀ ≫ H = f ≫ A) (H₁ : ι₁ ≫ H = b ≫ ψ)
    (hH : IsIso (homotopyHo H H₀ H₁)) {F : HomotopyCategory ((truncation 2).obj M)}
    {G : HomotopyCategory ((truncation 2).obj N)} {ε : (mapHo b).obj F ⟶ G}
    (h : ∀ (α : mapHo (f ≫ e.hom) ⋙ mapHo (e.inv ≫ A ≫ e₁.hom) ≅ mapHo b ⋙ mapHo (ψ ≫ e₁.hom))
      (W), Function.Bijective fun g : W ⟶ (mapHo (f ≫ e.hom)).obj F =>
        (mapHo (e.inv ≫ A ≫ e₁.hom)).map g ≫ α.hom.app F ≫ (mapHo (ψ ≫ e₁.hom)).map ε)
    (V : HomotopyCategory ((truncation 2).obj X)) :
    Function.Bijective fun g : V ⟶ (mapHo f).obj F =>
      (mapHo A).map g ≫ (homotopyHo H H₀ H₁).app F ≫ (mapHo ψ).map ε := by
  obtain ⟨ε, rfl⟩ := TwoCells.exists_homMk_eq ε
  let β : mapHo e.hom ⋙ mapHo (e.inv ≫ A ≫ e₁.hom) ≅ mapHo A ⋙ mapHo e₁.hom :=
    eqToIso (by rw [← mapHo_comp, ← mapHo_comp, e.hom_inv_id_assoc])
  refine bijective_map_comp_of_iso (FreeSections.bijective_mapHo_map e.hom)
    (FreeSections.bijective_mapHo_map e₁.hom) β ?_
  let α : mapHo (f ≫ e.hom) ⋙ mapHo (e.inv ≫ A ≫ e₁.hom) ≅ mapHo b ⋙ mapHo (ψ ≫ e₁.hom) :=
    NatIso.ofComponents (fun x => β.app ((mapHo f).obj x) ≪≫
      (mapHo e₁.hom).mapIso (asIso ((homotopyHo H H₀ H₁).app x))) fun {x y} g => by
        obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq g
        have h₁ := β.hom.naturality_assoc ((mapHo f).map (HomotopyCategory.homMk g.toTruncated))
          ((mapHo e₁.hom).map ((homotopyHo H H₀ H₁).app y))
        have h₂ := congrArg (mapHo e₁.hom).map
          ((homotopyHo H H₀ H₁).naturality (HomotopyCategory.homMk g.toTruncated))
        rw [Functor.map_comp, Functor.map_comp] at h₂
        exact (h₁.trans (congrArg (_ ≫ ·) h₂)).trans (Category.assoc _ _ _).symm
  refine (congrArg Function.Bijective (funext fun g => congrArg (_ ≫ ·) ?_)).mpr
    (h α ((mapHo e.hom).obj V))
  exact (congrArg (β.hom.app ((mapHo f).obj F) ≫ ·) (Functor.map_comp (mapHo e₁.hom) _ _)).trans
    (Category.assoc _ _ _).symm

/-- Composites of arrows given by edges only depend on the edges. -/
theorem homMk_eq_comp {X : SSet.{u}} {a b c a' b' c' : X _⦋0⦌} {e : Edge a c} {e₁ : Edge a b}
    {e₂ : Edge b c} {f : Edge a' c'} {f₁ : Edge a' b'} {f₂ : Edge b' c'} (h : e.edge = f.edge)
    (h₁ : e₁.edge = f₁.edge) (h₂ : e₂.edge = f₂.edge) (hf : HomotopyCategory.homMk f.toTruncated =
      HomotopyCategory.homMk f₁.toTruncated ≫ HomotopyCategory.homMk f₂.toTruncated) :
    HomotopyCategory.homMk e.toTruncated =
      HomotopyCategory.homMk e₁.toTruncated ≫ HomotopyCategory.homMk e₂.toTruncated := by
  obtain rfl : a = a' := by rw [← e₁.src_eq, ← f₁.src_eq, h₁]
  obtain rfl : b = b' := by rw [← e₂.src_eq, ← f₂.src_eq, h₂]
  obtain rfl : c = c' := by rw [← e₂.tgt_eq, ← f₂.tgt_eq, h₂]
  obtain rfl : e = f := Edge.ext h
  obtain rfl : e₁ = f₁ := Edge.ext h₁
  obtain rfl : e₂ = f₂ := Edge.ext h₂
  exact hf

attribute [local instance] quasicategory_fibre

/-- **One arrow gives a family of arrows.**  Let `P` and `Ψ` be families of functors over `S` and
`A` a map over `S` with `P A = b Ψ`.  An arrow `ε` from `b F` gives arrows from `A` of the values of
`P` at `F`, and these are couniversal for `A` if `ε` is so. -/
theorem exists_family_of_arrow {S X X₁ M M₁ : SSet.{u}} {n : X ⟶ S} {n₁ : X₁ ⟶ S}
    [InnerFibration n] [InnerFibration n₁] [Quasicategory M] [Quasicategory M₁] [Quasicategory X₁]
    {A : X ⟶ X₁} (hA : A ≫ n₁ = n) {b : M ⟶ M₁} {P : S ⊗ M ⟶ X} (hP : P ≫ n = fst _ _)
    {Ψ : S ⊗ M₁ ⟶ X₁} (hΨ : Ψ ≫ n₁ = fst _ _)
    (h : AreNaturallyEquivalentOver n₁ (P ≫ A) (S ◁ b ≫ Ψ)) {F : M _⦋0⦌} {G : M₁ _⦋0⦌}
    (ε : Edge (b.app _ F) G) :
    ∃ κ : S ⊗ Δ[1] ⟶ X₁, ι₀ ≫ κ = (lift (𝟙 _) (SSet.const F) ≫ P) ≫ A ∧
      ι₁ ≫ κ = lift (𝟙 _) (SSet.const G) ≫ Ψ ∧ κ ≫ n₁ = fst _ _ ≫ 𝟙 _ ∧
      ∀ (k s : S _⦋0⦌) (z : (fibre n s : SSet.{u}) _⦋0⦌),
        (lift (𝟙 _) (SSet.const F) ≫ P).app _ k = z.1 →
        ∀ (w) (e : Edge ((fibreMap A hA s).app _ z) w),
          e.edge.1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ κ) →
        ∀ {Y Y₁ : SSet.{u}} (i : (fibre n s : SSet.{u}) ≅ Y) (i₁ : (fibre n₁ s : SSet.{u}) ≅ Y₁)
          {p : M ⟶ fibre n s} {ψ : M₁ ⟶ fibre n₁ s},
          p ≫ (fibre n s).ι = lift (SSet.const s) (𝟙 _) ≫ P →
          ψ ≫ (fibre n₁ s).ι = lift (SSet.const s) (𝟙 _) ≫ Ψ →
          (∀ (α : mapHo (p ≫ i.hom) ⋙ mapHo (i.inv ≫ fibreMap A hA s ≫ i₁.hom) ≅
              mapHo b ⋙ mapHo (ψ ≫ i₁.hom)) (W), Function.Bijective
                fun g : W ⟶ (mapHo (p ≫ i.hom)).obj (HomotopyCategory.mk F) =>
                  (mapHo (i.inv ≫ fibreMap A hA s ≫ i₁.hom)).map g ≫
                    α.hom.app (HomotopyCategory.mk F) ≫
                      (mapHo (ψ ≫ i₁.hom)).map (HomotopyCategory.homMk ε.toTruncated)) →
          ∀ V, Function.Bijective fun
            g : V ⟶ HomotopyCategory.mk (V := (truncation 2).obj (fibre _ s : SSet.{u})) z =>
            (mapHo (fibreMap A hA s)).map g ≫ HomotopyCategory.homMk e.toTruncated := by
  obtain ⟨-, H, H₀, H₁, hH, hHi⟩ := h
  have hPA : (P ≫ A) ≫ n₁ = fst _ _ := by rw [Category.assoc, hA, hP]
  rw [hPA] at hH
  let f : S ⟶ S ⊗ M := lift (𝟙 _) (SSet.const F)
  let d : Δ[1] ⟶ M₁ := SSet.yonedaEquiv.symm ε.edge
  have h₁ : (f ▷ Δ[1] ≫ H) ≫ n₁ = fst _ _ ≫ 𝟙 _ := by
    rw [Category.assoc, hH, whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) (lift_fst _ _)
  have h₂ : (S ◁ d ≫ Ψ) ≫ n₁ = fst _ _ ≫ 𝟙 _ := by
    rw [Category.assoc, hΨ, whiskerLeft_fst, Category.comp_id]
  have hd₀ : ι₀ ≫ S ◁ d = f ≫ S ◁ b := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerLeft_fst, ι₀_fst, Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, ι₀_snd_yonedaEquiv_symm, ε.src_eq, Category.assoc,
        whiskerLeft_snd, lift_snd_assoc, const_comp]
  have hd₁ : ι₁ ≫ S ◁ d = lift (𝟙 _) (SSet.const G) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerLeft_fst, ι₁_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, ι₁_snd_yonedaEquiv_symm, ε.tgt_eq, lift_snd]
  obtain ⟨κ, κ₀, κ₁, hκ, -, eκ⟩ := exists_comp_over (q := n₁) (t := 𝟙 _)
    (f := f ≫ P ≫ A) (g := f ≫ _ ◁ b ≫ Ψ) (h := lift (𝟙 _) (SSet.const G) ≫ Ψ)
    (a := f ▷ Δ[1] ≫ H) (b := S ◁ d ≫ Ψ) (by rw [ι₀_comp_assoc, H₀]) (by rw [ι₁_comp_assoc, H₁])
    (by rw [reassoc_of% hd₀]) (by rw [reassoc_of% hd₁]) h₁ h₂
  refine ⟨κ, κ₀.trans (Category.assoc _ _ _).symm, κ₁, hκ, fun k s z hz w e he Y Y₁ i i₁ p ψ hp hψ
    hb V => ?_⟩
  obtain rfl : k = s := by
    refine Eq.trans ?_ ((vertex_mem_fibre_iff _ _ _).1 z.2)
    rw [← hz]
    refine congrArg (fun g => g.app (op ⦋0⦌) k) (show 𝟙 _ = (f ≫ P) ≫ n from ?_)
    rw [Category.assoc, hP, lift_fst]
  have hι {X Y : SSet.{u}} {π : X ⟶ S} {π' : Y ⟶ S} (f : X ⟶ Y) (h : f ≫ π' = π) :
      fibreMap f h k ≫ (fibre π' k).ι = (fibre π k).ι ≫ f := Subcomplex.lift_ι _ _
  let j : M ⟶ fibre (fst S M) k :=
    Subcomplex.lift (lift (SSet.const k) (𝟙 _)) (range_le_fibre _ _ _ (lift_fst _ _))
  have hj : j ≫ (fibre _ _).ι = lift (SSet.const k) (𝟙 _) := Subcomplex.lift_ι _ _
  have hΨb : (S ◁ b ≫ Ψ) ≫ n₁ = fst _ _ := by rw [Category.assoc, hΨ, whiskerLeft_fst]
  have H₀' : ι₀ ≫ j ▷ Δ[1] ≫ fibreTransformation H hH k = p ≫ fibreMap A hA k := by
    rw [ι₀_comp_assoc, ι₀_fibreTransformation hH k hPA H₀, ← cancel_mono (fibre n₁ k).ι,
      Category.assoc, hι, reassoc_of% hj, Category.assoc, hι, reassoc_of% hp]
  have H₁' : ι₁ ≫ j ▷ Δ[1] ≫ fibreTransformation H hH k = b ≫ ψ := by
    rw [ι₁_comp_assoc, ι₁_fibreTransformation hH k hΨb H₁, ← cancel_mono (fibre n₁ k).ι,
      Category.assoc, hι, reassoc_of% hj, Category.assoc, hψ, lift_whiskerLeft_assoc,
      comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp]
  have hi : IsIso (homotopyHo _ H₀' H₁') := by
    have (v : M _⦋0⦌) : IsIso ((homotopyHo _ H₀' H₁').app (HomotopyCategory.mk v)) := by
      have u₀ := ι₀_fibreTransformation hH k hPA H₀
      have u₁ := ι₁_fibreTransformation hH k hΨb H₁
      have h := isIso_fibreTransformation hPA hH hHi k (j.app _ v) u₀ u₁
      have h' := (MapEdge.isInvertibleTransformation_iff_at _ u₀ u₁ (j.app _ v)).2 h
      refine (MapEdge.isInvertibleTransformation_iff_at _ H₀' H₁' v).1 ?_
      rwa [lift_whiskerRight_assoc, const_comp]
    have (v : HomotopyCategory ((truncation 2).obj M)) : IsIso ((homotopyHo _ H₀' H₁').app v) :=
      this v.1.as
    exact NatIso.isIso_of_isIso_app _
  have key := bijective_mapHo_comp_homotopyHo i i₁ H₀' H₁' hi (F := HomotopyCategory.mk F)
    (ε := HomotopyCategory.homMk ε.toTruncated) hb V
  obtain rfl : z = p.app _ F := Subtype.ext (hz.symm.trans ((congrArg (P.app _) (Prod.ext
    (const_app_zero k F).symm (const_app_zero F k))).trans
      (congrArg (fun g => g.app (op ⦋0⦌) F) hp).symm))
  let k' : (fibre (𝟙 S) k : SSet.{u}) _⦋0⦌ := ⟨k, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  obtain rfl : w = ψ.app _ G := by
    refine e.tgt_eq.symm.trans (Subtype.ext ?_)
    refine (congrArg (X₁.δ 0) he).trans ((MapEdge.component κ κ₀ κ₁ k).tgt_eq.trans ?_)
    exact (congrArg (Ψ.app _) (Prod.ext (const_app_zero k G).symm (const_app_zero G k))).trans
      (congrArg (fun g => g.app (op ⦋0⦌) G) hψ).symm
  refine (congrArg Function.Bijective (funext fun g => congrArg (_ ≫ ·) ?_)).mpr key
  have t₀ : (f ≫ P ≫ A) ≫ n₁ = 𝟙 _ := by rw [Category.assoc, hPA, lift_fst]
  have t₁ : (f ≫ S ◁ b ≫ Ψ) ≫ n₁ = 𝟙 _ := by rw [Category.assoc, hΨb, lift_fst]
  have t₂ : (lift (𝟙 _) (SSet.const G) ≫ Ψ) ≫ n₁ = 𝟙 _ := by rw [Category.assoc, hΨ, lift_fst]
  have a₀ := ι₀_fibreTransformation h₁ k t₀ (by rw [ι₀_comp_assoc, H₀])
  have a₁ := ι₁_fibreTransformation h₁ k t₁ (by rw [ι₁_comp_assoc, H₁])
  have b₀ := ι₀_fibreTransformation h₂ k t₁ (by rw [reassoc_of% hd₀])
  have b₁ := ι₁_fibreTransformation h₂ k t₂ (by rw [reassoc_of% hd₁])
  have c₀ := ι₀_fibreTransformation hκ k t₀ κ₀
  have c₁ := ι₁_fibreTransformation hκ k t₂ κ₁
  refine homMk_eq_comp (e₁ := MapEdge.component _ H₀' H₁' F) (e₂ := ε.map ψ)
    (f := MapEdge.component _ c₀ c₁ k') (f₁ := MapEdge.component _ a₀ a₁ k')
    (f₂ := MapEdge.component _ b₀ b₁ k') ?_ ?_ ?_
    (congrArg (fun t => t.app (HomotopyCategory.mk k')) (eκ k a₀ a₁ b₀ b₁ c₀ c₁))
  · exact Subtype.ext (he.trans (Adjunction.component_edge_of_comp_ι (fibreTransformation_ι κ hκ k)
      k').symm)
  · refine Subtype.ext (Eq.trans ?_ (Adjunction.component_edge_of_comp_ι
      (fibreTransformation_ι _ h₁ k) k').symm)
    refine (congrArg Subtype.val (HoCat.component_whiskerRight (fibreTransformation H hH k) j
      F)).trans ((Adjunction.component_edge_of_comp_ι (fibreTransformation_ι H hH k) _).trans
        (Eq.trans ?_ (HoCat.component_whiskerRight H f k).symm))
    exact congrArg (fun x => SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))
      (Prod.ext (const_app_zero k F) (const_app_zero F k).symm)
  · refine Subtype.ext (Eq.trans ?_ (Adjunction.component_edge_of_comp_ι
      (fibreTransformation_ι _ h₂ k) k').symm)
    refine (congrArg (fun g => g.app (op ⦋1⦌) ε.edge) hψ).trans ?_
    have h := SSet.yonedaEquiv_comp d (lift (SSet.const k) (𝟙 _) ≫ Ψ)
    rw [Equiv.apply_symm_apply] at h
    rw [← h, lift_whiskerLeft_assoc, comp_lift_assoc, comp_const, Category.comp_id,
      Category.id_comp]

end SatakeTheory.CoarseFunctor

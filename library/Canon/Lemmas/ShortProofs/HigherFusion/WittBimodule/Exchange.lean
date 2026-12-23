import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# Extending a half-braiding along retracts

A half-braiding of an endomorphism `z` past the endomorphisms of an object `x` extends uniquely
to the 1-morphisms between objects that are retracts of `x` with compatible exchanges.
-/

universe w v u

open CategoryTheory Bicategory

namespace ShortProofs.HigherFusion.WittBimodule

variable {B : Type u} [Bicategory.{w, v} B] {x : B}

/-- A natural, monoidal half-braiding of an endomorphism past the endomorphisms of its object. -/
structure HalfBraid (z : x ⟶ x) where
  /-- The exchange. -/
  iso (h : x ⟶ x) : z ≫ h ≅ h ≫ z
  /-- The exchange is natural. -/
  natural {h h' : x ⟶ x} (η : h ⟶ h') : SquareComm (iso h) (iso h') η η
  /-- The exchange is monoidal. -/
  comp (h h' : x ⟶ x) : pasteNat (iso h) (iso h') = iso (h ≫ h')

variable {z : x ⟶ x} (H : HalfBraid z)

/-- An object that is a retract of `x`, with an endomorphism and exchanges with `z` along the
retract that agree with the half-braiding. -/
structure Retract where
  /-- The object. -/
  pt : B
  /-- Its endomorphism. -/
  endo : pt ⟶ pt
  /-- The 1-morphism to `x`. -/
  p : pt ⟶ x
  /-- The 1-morphism from `x`. -/
  q : x ⟶ pt
  /-- The inclusion of the identity. -/
  s : 𝟙 pt ⟶ p ≫ q
  /-- The retraction. -/
  r : p ≫ q ⟶ 𝟙 pt
  fac : s ≫ r = 𝟙 (𝟙 pt)
  /-- The exchange along `p`. -/
  φ : endo ≫ p ≅ p ≫ z
  /-- The exchange along `q`. -/
  ψ : z ≫ q ≅ q ≫ endo
  glue : pasteNat ψ φ = H.iso (q ≫ p)
  r_comm : SquareComm (pasteNat φ ψ) (idNat endo) r r

namespace Retract

variable {H} {M N P : Retract H}

/-- The 1-morphism that contains `u` as a retract. -/
abbrev hull (M N : Retract H) (u : M.pt ⟶ N.pt) : M.pt ⟶ N.pt :=
  (M.p ≫ ((M.q ≫ u) ≫ N.p)) ≫ N.q

/-- The inclusion into the hull. -/
def incl (M N : Retract H) (u : M.pt ⟶ N.pt) : u ⟶ hull M N u :=
  (λ_ u).inv ≫ M.s ▷ u ≫ (α_ _ _ _).hom ≫ M.p ◁ (ρ_ _).inv ≫ M.p ◁ ((M.q ≫ u) ◁ N.s) ≫
    M.p ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv

/-- The projection from the hull. -/
def proj (M N : Retract H) (u : M.pt ⟶ N.pt) : hull M N u ⟶ u :=
  (α_ _ _ _).hom ≫ M.p ◁ (α_ _ _ _).hom ≫ M.p ◁ ((M.q ≫ u) ◁ N.r) ≫
    M.p ◁ (ρ_ _).hom ≫ (α_ _ _ _).inv ≫ M.r ▷ u ≫ (λ_ u).hom

/-- The image of a 2-morphism between hulls. -/
def hullMap (M N : Retract H) {u u' : M.pt ⟶ N.pt} (η : u ⟶ u') : hull M N u ⟶ hull M N u' :=
  (M.p ◁ ((M.q ◁ η) ▷ N.p)) ▷ N.q

theorem incl_proj (M N : Retract H) (u : M.pt ⟶ N.pt) :
    incl M N u ≫ proj M N u = 𝟙 u := by
  unfold incl proj hull
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_inv_hom_assoc]
  slice_lhs 5 6 => rw [← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp, N.fac]
  simp [← comp_whiskerRight_assoc, M.fac]

theorem proj_natural (M N : Retract H) {u u' : M.pt ⟶ N.pt} (η : u ⟶ u') :
    hullMap M N η ≫ proj M N u' = proj M N u ≫ η := by
  unfold proj hullMap hull
  calc _ = 𝟙 _ ⊗≫ (((M.p ≫ M.q) ◁ η) ▷ (N.p ≫ N.q) ≫ ((M.p ≫ M.q) ≫ u') ◁ N.r) ⊗≫
          M.r ▷ u' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((M.p ≫ M.q) ≫ u) ◁ N.r ⊗≫ ((M.p ≫ M.q) ◁ η ≫ M.r ▷ u') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The exchange on the hull. -/
def hullIso (M N : Retract H) (u : M.pt ⟶ N.pt) :
    M.endo ≫ hull M N u ≅ hull M N u ≫ N.endo :=
  pasteNat (pasteNat M.φ (H.iso ((M.q ≫ u) ≫ N.p))) N.ψ

theorem hullIso_natural {u u' : M.pt ⟶ N.pt} (η : u ⟶ u') :
    SquareComm (hullIso M N u) (hullIso M N u') (hullMap M N η) (hullMap M N η) :=
  ((H.natural _).whiskerLeft M.φ).whiskerRight N.ψ

/-- An exchange agrees with the half-braiding along the retracts. -/
def IsExchange {u : M.pt ⟶ N.pt} (e : M.endo ≫ u ≅ u ≫ N.endo) : Prop :=
  pasteNat (pasteNat M.ψ e) N.φ = H.iso ((M.q ≫ u) ≫ N.p)

theorem IsExchange.squareComm_proj {u : M.pt ⟶ N.pt} {e : M.endo ≫ u ≅ u ≫ N.endo}
    (he : IsExchange e) : SquareComm (hullIso M N u) e (proj M N u) (proj M N u) := by
  rw [IsExchange] at he
  rw [hullIso, ← he]
  exact (SquareComm.associator_hom M.φ _ N.ψ).comp
    (((SquareComm.associator_hom (pasteNat M.ψ e) N.φ N.ψ).whiskerLeft M.φ).comp
      (((N.r_comm.whiskerLeft (pasteNat M.ψ e)).whiskerLeft M.φ).comp
        (((SquareComm.rightUnitor_hom (pasteNat M.ψ e)).whiskerLeft M.φ).comp
          ((SquareComm.associator_inv M.φ M.ψ e).comp
            ((M.r_comm.whiskerRight e).comp (SquareComm.leftUnitor_hom e))))))

theorem eq_of_squareComm {a b : B} {Za : a ⟶ a} {Zb : b ⟶ b} {u v : a ⟶ b} {η : u ⟶ v}
    [IsSplitEpi η] {n : Za ≫ u ≅ u ≫ Zb} {m m' : Za ≫ v ≅ v ≫ Zb} (h : SquareComm n m η η)
    (h' : SquareComm n m' η η) : m = m' := by
  have : Epi (Za ◁ η) := (IsSplitEpi.mk' ⟨Za ◁ section_ η, by
    rw [← Bicategory.whiskerLeft_comp, IsSplitEpi.id, Bicategory.whiskerLeft_id]⟩).epi
  exact Iso.ext ((cancel_epi (Za ◁ η)).1 (h.trans h'.symm))

theorem eq_of_squareComm_isIso {a b : B} {Za : a ⟶ a} {Zb : b ⟶ b} {u v : a ⟶ b} {η : u ⟶ v}
    [IsIso η] {n n' : Za ≫ u ≅ u ≫ Zb} {m : Za ≫ v ≅ v ≫ Zb} (h : SquareComm n m η η)
    (h' : SquareComm n' m η η) : n = n' :=
  Iso.ext ((cancel_mono (η ▷ Zb)).1 (h.symm.trans h'))

theorem isExchange_hullIso (u : M.pt ⟶ N.pt) : IsExchange (hullIso M N u) := by
  unfold IsExchange hullIso
  have h1 := (SquareComm.associator_inv M.ψ (pasteNat M.φ (H.iso ((M.q ≫ u) ≫ N.p)))
    N.ψ).whiskerRight N.φ
  have h2 := SquareComm.associator_hom (pasteNat M.ψ (pasteNat M.φ (H.iso ((M.q ≫ u) ≫ N.p))))
    N.ψ N.φ
  have h3 := (SquareComm.associator_inv M.ψ M.φ (H.iso ((M.q ≫ u) ≫ N.p))).whiskerRight
    (pasteNat N.ψ N.φ)
  have h := (h1.comp h2).comp h3
  rw [M.glue, N.glue, H.comp, H.comp] at h
  exact eq_of_squareComm_isIso (η := _) h (H.natural _)

theorem squareComm_proj_incl (u : M.pt ⟶ N.pt) :
    SquareComm (hullIso M N u) (hullIso M N u) (proj M N u ≫ incl M N u)
      (proj M N u ≫ incl M N u) := by
  rw [← proj_natural M N (incl M N u)]
  exact (hullIso_natural _).comp (isExchange_hullIso u).squareComm_proj

/-- The extension of the half-braiding to a 1-morphism between retracts. -/
def exchange (M N : Retract H) (u : M.pt ⟶ N.pt) : M.endo ≫ u ≅ u ≫ N.endo where
  hom := M.endo ◁ incl M N u ≫ (hullIso M N u).hom ≫ proj M N u ▷ N.endo
  inv := incl M N u ▷ N.endo ≫ (hullIso M N u).inv ≫ M.endo ◁ proj M N u
  hom_inv_id := by
    simp only [Category.assoc, ← comp_whiskerRight_assoc]
    rw [← reassoc_of% (squareComm_proj_incl u), Iso.hom_inv_id_assoc,
      ← Bicategory.whiskerLeft_comp, Category.assoc, incl_proj, Category.comp_id,
      ← Bicategory.whiskerLeft_comp, incl_proj, Bicategory.whiskerLeft_id]
  inv_hom_id := by
    simp only [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc]
    rw [reassoc_of% (squareComm_proj_incl u), Iso.inv_hom_id_assoc,
      ← comp_whiskerRight, Category.assoc, incl_proj, Category.comp_id,
      ← comp_whiskerRight, incl_proj, id_whiskerRight]

theorem exchange_squareComm_proj (u : M.pt ⟶ N.pt) :
    SquareComm (hullIso M N u) (exchange M N u) (proj M N u) (proj M N u) := by
  unfold SquareComm exchange
  rw [← Bicategory.whiskerLeft_comp_assoc, reassoc_of% (squareComm_proj_incl u),
    ← comp_whiskerRight, Category.assoc, incl_proj, Category.comp_id]

instance isSplitEpi_proj (u : M.pt ⟶ N.pt) : IsSplitEpi (proj M N u) :=
  IsSplitEpi.mk' ⟨incl M N u, incl_proj M N u⟩

instance isSplitEpi_r : IsSplitEpi M.r := IsSplitEpi.mk' ⟨M.s, M.fac⟩

instance isSplitEpi_whiskerLeft {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h)
    [IsSplitEpi η] : IsSplitEpi (f ◁ η) :=
  IsSplitEpi.mk' ⟨f ◁ section_ η, by
    rw [← Bicategory.whiskerLeft_comp, IsSplitEpi.id, Bicategory.whiskerLeft_id]⟩

instance isSplitEpi_whiskerRight {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c)
    [IsSplitEpi η] : IsSplitEpi (η ▷ h) :=
  IsSplitEpi.mk' ⟨section_ η ▷ h, by
    rw [← comp_whiskerRight, IsSplitEpi.id, id_whiskerRight]⟩

instance isSplitEpi_comp {a b : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) [IsSplitEpi η]
    [IsSplitEpi θ] : IsSplitEpi (η ≫ θ) :=
  IsSplitEpi.mk' ⟨section_ θ ≫ section_ η, by simp⟩

/-- The extension agrees with the half-braiding along the retracts. -/
theorem isExchange_exchange (u : M.pt ⟶ N.pt) : IsExchange (exchange M N u) := by
  have h := ((exchange_squareComm_proj u).whiskerLeft M.ψ).whiskerRight N.φ
  rw [isExchange_hullIso u] at h
  exact eq_of_squareComm h (H.natural _)

/-- The extension is the only exchange that agrees with the half-braiding. -/
theorem IsExchange.eq_exchange {u : M.pt ⟶ N.pt} {e : M.endo ≫ u ≅ u ≫ N.endo}
    (he : IsExchange e) : e = exchange M N u :=
  eq_of_squareComm he.squareComm_proj (exchange_squareComm_proj u)

/-- The extension is natural. -/
theorem exchange_natural {u u' : M.pt ⟶ N.pt} (η : u ⟶ u') :
    SquareComm (exchange M N u) (exchange M N u') η η := by
  unfold SquareComm
  have h := (hullIso_natural η).comp (exchange_squareComm_proj u')
  rw [proj_natural] at h
  rw [← cancel_epi (M.endo ◁ proj M N u), reassoc_of% (exchange_squareComm_proj u),
    ← comp_whiskerRight, ← Category.assoc, ← Bicategory.whiskerLeft_comp]
  exact h

/-- Exchanges that agree with the half-braiding paste to one. -/
theorem IsExchange.paste {u : M.pt ⟶ N.pt} {v : N.pt ⟶ P.pt} {e : M.endo ≫ u ≅ u ≫ N.endo}
    {e' : N.endo ≫ v ≅ v ≫ P.endo} (he : IsExchange e) (he' : IsExchange e') :
    IsExchange (pasteNat e e') := by
  have h0 := SquareComm.associator_hom (pasteNat M.ψ e) N.φ (pasteNat (pasteNat N.ψ e') P.φ)
  have h1 := ((SquareComm.associator_inv N.φ (pasteNat N.ψ e') P.φ).comp
    (((SquareComm.associator_inv N.φ N.ψ e').whiskerRight P.φ).comp
      (((N.r_comm.whiskerRight e').whiskerRight P.φ).comp
        ((SquareComm.leftUnitor_hom e').whiskerRight P.φ)))).whiskerLeft (pasteNat M.ψ e)
  have h2 := (SquareComm.associator_inv (pasteNat M.ψ e) e' P.φ).comp
    ((SquareComm.associator_hom M.ψ e e').whiskerRight P.φ)
  have h := h0.comp (h1.comp h2)
  rw [he, he', H.comp] at h
  exact eq_of_squareComm h (H.natural _)

/-- The extension is monoidal. -/
theorem exchange_comp (u : M.pt ⟶ N.pt) (v : N.pt ⟶ P.pt) :
    pasteNat (exchange M N u) (exchange N P v) = exchange M P (u ≫ v) :=
  ((isExchange_exchange u).paste (isExchange_exchange v)).eq_exchange

end Retract

/-- An exchange past an identity that is idempotent under pasting is the identity square. -/
theorem eq_idNat_of_idempotent {a : B} {Za : a ⟶ a} {n : Za ≫ 𝟙 a ≅ 𝟙 a ≫ Za}
    (h : SquareComm (pasteNat n n) n (λ_ (𝟙 a)).hom (λ_ (𝟙 a)).hom) : n = idNat Za := by
  have h' : pasteNat n n = pasteNat (idNat Za) n :=
    Retract.eq_of_squareComm_isIso h (SquareComm.leftUnitor_hom n)
  have h2 := congrArg Iso.hom h'
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    cancel_epi] at h2
  simp only [← Category.assoc, cancel_mono] at h2
  refine Iso.ext ?_
  rw [← cancel_epi (ρ_ (Za ≫ 𝟙 a)).hom, ← rightUnitor_naturality, ← rightUnitor_naturality, h2]

namespace HalfBraid

variable {H}

/-- The half-braiding past the identity is the identity square. -/
theorem iso_id : H.iso (𝟙 x) = idNat z :=
  eq_idNat_of_idempotent (by rw [H.comp]; exact H.natural _)

variable (H)

/-- The object itself, as a retract of itself. -/
@[reducible] def base : Retract H where
  pt := x
  endo := z
  p := 𝟙 x
  q := 𝟙 x
  s := (λ_ (𝟙 x)).inv
  r := (λ_ (𝟙 x)).hom
  fac := Iso.inv_hom_id _
  φ := idNat z
  ψ := idNat z
  glue := by rw [← iso_id (H := H), H.comp]
  r_comm := SquareComm.leftUnitor_hom _

/-- On the object itself the extension is the half-braiding. -/
theorem exchange_base (h : x ⟶ x) : Retract.exchange H.base H.base h = H.iso h := by
  have h1 := ((SquareComm.leftUnitor_hom (H.iso h)).whiskerRight (idNat z)).comp
    (SquareComm.rightUnitor_hom (H.iso h))
  have h2 : Retract.IsExchange (M := H.base) (N := H.base) (H.iso h) :=
    @Retract.eq_of_squareComm_isIso _ _ _ _ _ _ _ _ ((λ_ h).hom ▷ 𝟙 x ≫ (ρ_ h).hom)
      inferInstance _ _ _ h1 (H.natural _)
  exact h2.eq_exchange.symm

end HalfBraid

namespace Retract

/-- Commuting 2-cells between the endomorphisms pass along a split epimorphism of 1-morphisms. -/
theorem legsComm_of_squareComm {a b : B} {Za Za' : a ⟶ a} {Zb Zb' : b ⟶ b} {u v : a ⟶ b}
    {η : u ⟶ v} [IsSplitEpi η] {n : Za ≫ u ≅ u ≫ Zb} {m : Za ≫ v ≅ v ≫ Zb}
    {n' : Za' ≫ u ≅ u ≫ Zb'} {m' : Za' ≫ v ≅ v ≫ Zb'} {s : Za ⟶ Za'} {t : Zb ⟶ Zb'}
    (hm : SquareComm n m η η) (hm' : SquareComm n' m' η η) (h : LegsComm n n' s t) :
    LegsComm m m' s t := by
  unfold LegsComm SquareComm at *
  rw [← cancel_epi (Za ◁ η), ← Category.assoc, whisker_exchange, Category.assoc, hm',
    reassoc_of% h, whisker_exchange, ← Category.assoc, ← hm, Category.assoc]

end Retract

/-- The data of a condensation of `x` through the retract `M`, with exchanges of an endomorphism
`c` of `x` and `C` of `M.pt` along it. -/
structure Passage (M : Retract H) (F : x ⟶ M.pt) (G : M.pt ⟶ x) (S : 𝟙 x ⟶ F ≫ G)
    (R : F ≫ G ⟶ 𝟙 x) (c : x ⟶ x) (C : M.pt ⟶ M.pt) where
  /-- The exchange along `F`. -/
  χF : c ≫ F ≅ F ≫ C
  /-- The exchange along `G`. -/
  χG : C ≫ G ≅ G ≫ c
  s_comm : SquareComm (idNat c) (pasteNat χF χG) S S
  r_comm : SquareComm (pasteNat χF χG) (idNat c) R R

variable {H} {M : Retract H} {F : x ⟶ M.pt} {G : M.pt ⟶ x} {S : 𝟙 x ⟶ F ≫ G}
  {R : F ≫ G ⟶ 𝟙 x}

/-- The map from `z` to its average along a condensation. -/
def forth (M : Retract H) (F : x ⟶ M.pt) (G : M.pt ⟶ x) (S : 𝟙 x ⟶ F ≫ G) :
    z ⟶ (F ≫ M.endo) ≫ G :=
  (ρ_ z).inv ≫ z ◁ S ≫ (α_ z F G).inv ≫ (Retract.exchange H.base M F).hom ▷ G

/-- The map from the average along a condensation to `z`. -/
def back (M : Retract H) (F : x ⟶ M.pt) (G : M.pt ⟶ x) (R : F ≫ G ⟶ 𝟙 x) :
    (F ≫ M.endo) ≫ G ⟶ z :=
  (Retract.exchange H.base M F).inv ▷ G ≫ (α_ z F G).hom ≫ z ◁ R ≫ (ρ_ z).hom

theorem forth_back (h : S ≫ R = 𝟙 _) : forth M F G S ≫ back M F G R = 𝟙 z := by
  change ((ρ_ z).inv ≫ z ◁ S ≫ (α_ z F G).inv ≫
    (Retract.exchange H.base M F).hom ▷ G) ≫ (Retract.exchange H.base M F).inv ▷ G ≫
      (α_ z F G).hom ≫ z ◁ R ≫ (ρ_ z).hom = 𝟙 z
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, h, Bicategory.whiskerLeft_id, Category.id_comp,
    Iso.inv_hom_id]

namespace Passage

variable {c : x ⟶ x} {C : M.pt ⟶ M.pt} (P : Passage H M F G S R c C)

/-- The exchange of `c` with the average. -/
def square : c ≫ (F ≫ M.endo) ≫ G ≅ ((F ≫ M.endo) ≫ G) ≫ c :=
  pasteNat (pasteNat P.χF (Retract.exchange M M C).symm) P.χG

theorem exchange_comm : SquareComm (pasteNat (H.iso c).symm P.χF)
    (pasteNat P.χF (Retract.exchange M M C).symm) (Retract.exchange H.base M F).hom
    (Retract.exchange H.base M F).hom := by
  have h : SquareComm (pasteNat (H.iso c) (Retract.exchange H.base M F))
      (pasteNat (Retract.exchange H.base M F) (Retract.exchange M M C)) P.χF.hom P.χF.hom := by
    rw [← HalfBraid.exchange_base H c]
    exact (congrArg₂ (fun a b => SquareComm a b P.χF.hom P.χF.hom)
      (Retract.exchange_comp (M := H.base) (N := H.base) (P := M) c F)
      (Retract.exchange_comp (M := H.base) (N := M) (P := M) F C)).mpr
      (Retract.exchange_natural (M := H.base) (N := M) P.χF.hom)
  exact (h.transpose _ _ _ _ _ _).inv (Retract.exchange H.base M F).symm
    (Retract.exchange H.base M F).symm

/-- The map from `z` to the average commutes with the exchanges of `c`. -/
theorem forth_comm : SquareComm (H.iso c).symm P.square (forth M F G S) (forth M F G S) :=
  (SquareComm.inv (ρ_ z) (ρ_ z) (SquareComm.rightUnitor_hom _)).comp
    ((P.s_comm.whiskerLeft _).comp ((SquareComm.associator_inv _ P.χF P.χG).comp
      (P.exchange_comm.whiskerRight P.χG)))

/-- The map from the average to `z` commutes with the exchanges of `c`. -/
theorem back_comm : SquareComm P.square (H.iso c).symm (back M F G R) (back M F G R) :=
  ((SquareComm.inv _ _ P.exchange_comm).whiskerRight P.χG).comp
    ((SquareComm.associator_hom _ P.χF P.χG).comp
      ((P.r_comm.whiskerLeft _).comp (SquareComm.rightUnitor_hom _)))

end Passage

end ShortProofs.HigherFusion.WittBimodule

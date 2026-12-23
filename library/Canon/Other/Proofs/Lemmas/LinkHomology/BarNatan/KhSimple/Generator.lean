import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Cancel
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Admissible

/-!
# Generators between trivial tangles

Between single smoothings whose boundary curves bound discs the discs generate the maps of their
degree: products of pairings, saddles, births, deaths. Generators pass along homogeneous
homotopy equivalences and along attaching a strip that can be cancelled, and a map that no number
but a sign divides is one as soon as some generator exists.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UndottedCob

variable {n : ℕ} {K K' L L' : CochainComplex (Mat_ (UndottedCob ℤ n)) ℤ} {d a b : ℤ}

/-- The negative of a homogeneous map is homogeneous. -/
theorem IsHomogeneousMap.zsmul {f : K ⟶ L} (hf : IsHomogeneousMap d f) (c : ℤ) :
    IsHomogeneousMap d (c • f) := fun r i j => Submodule.smul_mem _ c (hf r i j)

/-- Between single smoothings in one degree a map by discs is a generator. -/
theorem isDegreeGenerator_of_single (r₀ : ℤ) (hK : ∀ r, r ≠ r₀ → IsEmpty (K.X r).ι)
    (hL : ∀ r, r ≠ r₀ → IsEmpty (L.X r).ι) [Unique (K.X r₀).ι] [Unique (L.X r₀).ι] (f : K ⟶ L)
    (φ : Cobordism ((K.X r₀).X default).smoothing ((L.X r₀).X default).smoothing)
    (hφ : φ.IsDiscs) (hf : f.f r₀ default default = ofCobordism φ hφ.isUndotted) :
    IsDegreeGenerator φ.degree f := by
  have heq : ∀ {x y : K ⟶ L}, Homotopy x y → x = y := fun {x y} h => by
    ext r : 1
    refine Mat_.hom_ext _ _ fun i j => ?_
    rcases eq_or_ne r r₀ with rfl | hr
    · rw [h.comm r, dNext_eq _ (show (ComplexShape.up ℤ).Rel r (r + 1) from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (r - 1) r from sub_add_cancel r 1)]
      have hnext := hK (r + 1) (by omega)
      have hprev := hL (r - 1) (by omega)
      simp [Mat_.add_apply, Mat_.comp_apply]
    · exact (hK r hr).elim i
  have key : ∀ {x y : K ⟶ L}, x.f r₀ default default = y.f r₀ default default → x = y := by
    intro x y h
    ext r : 1
    refine Mat_.hom_ext _ _ fun i j => ?_
    rcases eq_or_ne r r₀ with rfl | hr
    · rw [Subsingleton.elim i default, Subsingleton.elim j default, h]
    · exact (hK r hr).elim i
  refine ⟨fun r i j => ?_, fun g hg => ?_, fun c ⟨h⟩ => ?_⟩
  · rcases eq_or_ne r r₀ with rfl | hr
    · rw [Subsingleton.elim i default, Subsingleton.elim j default, hf]
      exact ofCobordism_mem_homDegree _ _
    · exact (hK r hr).elim i
  · obtain ⟨c, hc⟩ := exists_smul_of_mem_homDegree hφ (hg r₀ default default)
    refine ⟨c, ⟨Homotopy.ofEq (key ?_)⟩⟩
    show g.f r₀ default default = c • f.f r₀ default default
    rw [hc, hf]
  · refine eq_zero_of_smul_ofCobordism (k := ℤ) hφ ?_
    rw [← hf]
    exact congrArg (fun x : K ⟶ L => x.f r₀ default default) (heq h)

/-- Generators pass along homogeneous homotopy equivalences of both ends. -/
theorem IsDegreeGenerator.of_homotopyEquiv {f : K ⟶ L} (h : IsDegreeGenerator d f)
    (e : HomotopyEquiv K K') (he : IsHomogeneousMap a e.hom) (he' : IsHomogeneousMap (-a) e.inv)
    (e₁ : HomotopyEquiv L L') (h₁ : IsHomogeneousMap b e₁.hom)
    (h₁' : IsHomogeneousMap (-b) e₁.inv) :
    IsDegreeGenerator (-a + d + b) (e.inv ≫ f ≫ e₁.hom) := by
  refine ⟨by simpa [add_assoc] using he'.comp (h.isHomogeneous.comp h₁), fun g hg => ?_,
    fun c ⟨hc⟩ => ?_⟩
  · obtain ⟨c, ⟨hc⟩⟩ := h.exists_zsmul (e.hom ≫ g ≫ e₁.inv) (by
      convert he.comp (hg.comp h₁') using 1
      ring)
    refine ⟨c, ⟨?_⟩⟩
    refine ((Homotopy.ofEq (show g = 𝟙 K' ≫ g ≫ 𝟙 L' by simp)).trans
      ((e.homotopyInvHomId.symm.compRight (g ≫ 𝟙 L')).trans
        ((e₁.homotopyInvHomId.symm.compLeft g).compLeft (e.inv ≫ e.hom)))).trans ?_
    exact (Homotopy.ofEq (by simp only [Category.assoc])).trans
      ((((hc.compRight e₁.hom).compLeft e.inv)).trans (Homotopy.ofEq (by simp)))
  · refine h.eq_zero_of_homotopy c ⟨?_⟩
    refine ((Homotopy.ofEq (show c • f = 𝟙 K ≫ (c • f) ≫ 𝟙 L by simp)).trans
      ((e.homotopyHomInvId.symm.compRight ((c • f) ≫ 𝟙 L)).trans
        ((e₁.homotopyHomInvId.symm.compLeft (c • f)).compLeft (e.hom ≫ e.inv)))).trans ?_
    exact (Homotopy.ofEq (by simp)).trans
      ((((hc.compRight e₁.inv).compLeft e.hom)).trans (Homotopy.ofEq (by simp)))

/-- An equivalence out of a complex with `ℤ` as its maps of degree zero generates. -/
theorem IsDegreeGenerator.homotopyEquiv (h : IsDegreeGenerator 0 (𝟙 K)) (e : HomotopyEquiv K L)
    (he : IsHomogeneousMap a e.hom) (he' : IsHomogeneousMap (-a) e.inv) :
    IsDegreeGenerator a e.hom := by
  simpa [HomotopyEquiv.refl] using h.of_homotopyEquiv (HomotopyEquiv.refl K) (a := 0)
    (isHomogeneousMap_id K) (by simpa using isHomogeneousMap_id K) e he he'

/-- Where a generator exists, a map that only a sign divides is one. -/
theorem IsDegreeGenerator.of_primitive {f g : K ⟶ L} (hg : IsDegreeGenerator d g)
    (hf : IsHomogeneousMap d f)
    (h : ∀ (c : ℤ) (x : K ⟶ L), Nonempty (Homotopy f (c • x)) → c = 1 ∨ c = -1) :
    IsDegreeGenerator d f := by
  obtain ⟨c, ⟨hc⟩⟩ := hg.exists_zsmul f hf
  have hcc : c * c = 1 := by rcases h c g ⟨hc⟩ with rfl | rfl <;> rfl
  have hg' : Homotopy g (c • f) :=
    (Homotopy.ofEq (by rw [smul_smul, hcc, one_smul])).trans (hc.symm.smul c)
  refine ⟨hf, fun x hx => ?_, fun e ⟨he⟩ => ?_⟩
  · obtain ⟨e, ⟨he⟩⟩ := hg.exists_zsmul x hx
    exact ⟨e * c, ⟨he.trans ((hg'.smul e).trans (Homotopy.ofEq (mul_smul _ _ _).symm))⟩⟩
  · have := hg.eq_zero_of_homotopy (e * c)
      ⟨(Homotopy.ofEq (mul_smul _ _ _)).trans (((hc.symm.smul e)).trans he)⟩
    calc e = e * c * c := by rw [mul_assoc, hcc, mul_one]
      _ = 0 := by rw [this, zero_mul]

section Attach

variable {m : ℕ} {T T' : CochainComplex (Mat_ (UndottedCob ℤ m)) ℤ}
  {A B : CochainComplex (Mat_ (UndottedCob ℤ (m + m))) ℤ}
  [Finite (Σ s, (T.X s).ι)] [Finite (Σ s, (T'.X s).ι)] [Finite (Σ s, (A.X s).ι)]
  [Finite (Σ s, (B.X s).ι)]

/-- Attaching a strip, as an additive map of the maps between two complexes. -/
def attachAddHom (T T' : CochainComplex (Mat_ (UndottedCob ℤ m)) ℤ)
    (A : CochainComplex (Mat_ (UndottedCob ℤ (m + m))) ℤ) [Finite (Σ s, (T.X s).ι)]
    [Finite (Σ s, (T'.X s).ι)] [Finite (Σ s, (A.X s).ι)] :
    (T ⟶ T') →+ (attachComplex T A ⟶ attachComplex T' A) :=
  AddMonoidHom.mk' (fun f => attachMap f (𝟙 A)) fun f g => by
    have hupd : ∀ x : T ⟶ T',
        attachMaps x (𝟙 A) = Function.update (α := Fin 2)
          (β := fun i => attachFamily T A i ⟶ attachFamily T' A i)
          (attachMaps f (𝟙 A)) 0 x := fun x =>
      Function.eq_update_iff.2 ⟨rfl, fun
        | 0, h => absurd rfl h
        | 1, _ => rfl⟩
    exact (congrArg ((ArcCode.attach m).cobFunctor ℤ).tensorMap (hupd (f + g))).trans
      ((tensorMap_update_add (ArcCode.attach m) (K := attachFamily T A) (L := attachFamily T' A)
        (attachMaps f (𝟙 A)) (0 : Fin 2) f g).trans
        (congrArg₂ (· + ·) (congrArg _ (hupd f).symm) (congrArg _ (hupd g).symm)))

/-- A strip cancelled on both sides carries generators to generators. -/
theorem IsDegreeGenerator.attachMap {f : T ⟶ T'} (h : IsDegreeGenerator d f)
    (ε : HomotopyEquiv (straightComplex ℤ m) (stackComplex A B))
    (hε : IsHomogeneousMap 0 ε.hom) (hε' : IsHomogeneousMap 0 ε.inv)
    (η : HomotopyEquiv (straightComplex ℤ m) (stackComplex B A)) :
    IsDegreeGenerator d (Canon.BarNatan.attachMap f (𝟙 A)) := by
  have hsmul : ∀ c : ℤ, Canon.BarNatan.attachMap (c • f) (𝟙 A) =
      c • Canon.BarNatan.attachMap f (𝟙 A) := fun c => map_zsmul (attachAddHom T T' A) c f
  refine ⟨by simpa using h.isHomogeneous.attachMap (isHomogeneousMap_id A), fun φ hφ => ?_,
    fun c ⟨hc⟩ => h.eq_zero_of_homotopy c (nonempty_homotopy_of_attachMap ε
      ⟨(Homotopy.ofEq (hsmul c)).trans (hc.trans (Homotopy.ofEq
        (map_zero (attachAddHom T T' A)).symm))⟩)⟩
  obtain ⟨g, hg, ⟨hgφ⟩⟩ := exists_homotopy_attachMap hε hε' η hφ
  obtain ⟨c, ⟨hc⟩⟩ := h.exists_zsmul g hg
  exact ⟨c, ⟨hgφ.symm.trans
    ((nonempty_homotopy_attachMap hc (Homotopy.refl (𝟙 A))).some.trans
      (Homotopy.ofEq (hsmul c)))⟩⟩

end Attach

end Canon.BarNatan

end

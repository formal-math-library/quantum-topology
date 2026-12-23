import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AdicSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BaseScheme
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantConstructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.EtaleNeighbourhoods

/-!
# Sheaves on the lisse-étale site of a point

Over an algebraically closed field, a sheaf on the lisse-étale site of a point is constant, if it is
compatible with inverse images.

## Main results

* `WebsterWilliamson.Weil.toConstantSheaf`: the isomorphism of the sheaf with the constant sheaf.
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack QuotientStack.LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R]

section

variable {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {p q : LisseEtale S F}

theorem vanishesAt_map (f : p ⟶ q) {s : K.obj.obj (op q)} {T : PrimeSpectrum p.ring}
    (h : VanishesAt K s (T.comap f.algHom.toRingHom)) : VanishesAt K (K.obj.map f.op s) T := by
  obtain ⟨r, g, hg, ⟨Q, hQ⟩, h⟩ := h
  obtain ⟨r', g', f', T', hg', e, rfl, -⟩ := hg.exists_pullback T Q hQ.symm
  refine ⟨r', g', hg', ⟨T', rfl⟩, ?_⟩
  refine (congr($(K.obj.map_comp f.op g'.op) s)).symm.trans ?_
  refine (congrArg (fun f ↦ K.obj.map f.op s) e).trans ?_
  exact (congr($(K.obj.map_comp g.op f'.op) s)).trans
    ((congrArg (K.obj.map f'.op) h).trans (map_zero _))

theorem vanishesAt_of_map {f : q ⟶ p} (hf : IsEtale f) {s : K.obj.obj (op p)}
    {Q : PrimeSpectrum q.ring} (h : VanishesAt K (K.obj.map f.op s) Q) :
    VanishesAt K s (Q.comap f.algHom.toRingHom) := by
  obtain ⟨r, g, hg, ⟨Q', rfl⟩, h⟩ := h
  exact ⟨r, g ≫ f, hg.comp hf, ⟨Q', rfl⟩, (congr($(K.obj.map_comp f.op g.op) s)).trans h⟩

variable (K) in
/-- The sections that vanish near a point. -/
def vanishing (P : PrimeSpectrum p.ring) : Submodule R (K.obj.obj (op p)) where
  carrier := {s | VanishesAt K s P}
  add_mem' {s t} := by
    rintro ⟨q, f, hf, ⟨Q, rfl⟩, h⟩ ht
    refine vanishesAt_of_map hf ?_
    have h' : K.obj.map f.op (s + t) = K.obj.map f.op t := by rw [map_add, h, zero_add]
    exact h' ▸ vanishesAt_map f ht
  zero_mem' := ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, map_zero _⟩
  smul_mem' r s := fun ⟨q, f, hf, hP, h⟩ ↦ ⟨q, f, hf, hP, by rw [map_smul, h, smul_zero]⟩

end

section Point

theorem eq_toBase {p : LisseEtale (basePoint k) F} (f : p ⟶ base k F) : f = toBase p :=
  Hom.ext ((AlgHom.ext fun _ ↦ rfl).trans f.comp_structureMap) rfl

instance : ConnectedSpace (PrimeSpectrum (base k F).ring) :=
  inferInstanceAs (ConnectedSpace (PrimeSpectrum F))

/-- Every point of an étale scheme over the spectrum of an algebraically closed field is the image
of an étale section. -/
theorem exists_section [IsAlgClosed F] {q : LisseEtale (basePoint k) F} (hq : IsEtale (toBase q))
    (Q : PrimeSpectrum q.ring) : ∃ f : base k F ⟶ q, IsEtale f ∧ f ≫ toBase q = 𝟙 _ ∧
      ∀ T : PrimeSpectrum (base k F).ring, T.comap f.algHom.toRingHom = Q := by
  obtain ⟨z, hz, hQ⟩ := q.exists_value Q
  let f : base k F ⟶ q := .mk (p := base k F) z (hz.trans (AlgHom.ext fun _ ↦ rfl)) 1 rfl
  have h : f ≫ toBase q = 𝟙 _ := (eq_toBase _).trans (eq_toBase _).symm
  refine ⟨f, .of_comp hq (h ▸ .id), h, fun T ↦ ?_⟩
  let : Algebra F q.ring := q.structureMap.toRingHom.toAlgebra
  have : Algebra.Etale F q.ring := hq
  have := Algebra.FormallyUnramified.finite_of_free F q.ring
  have : IsArtinianRing q.ring := .of_finite F q.ring
  have hQ' : Q.asIdeal.IsMaximal := inferInstance
  refine PrimeSpectrum.ext (hQ'.eq_of_le (T.comap f.algHom.toRingHom).2.ne_top fun a ha ↦ ?_).symm
  change z a ∈ T.asIdeal
  rw [hQ a ha]
  exact zero_mem _

variable {K : Sheaf (lisseEtaleTopology (basePoint k) F) (ModuleCat.{0} R)}

theorem map_toBase {p q : LisseEtale (basePoint k) F} (f : p ⟶ q)
    (x : K.obj.obj (op (base k F))) :
    K.obj.map f.op (K.obj.map (toBase q).op x) = K.obj.map (toBase p).op x :=
  (congr($(K.obj.map_comp (toBase q).op f.op) x)).symm.trans
    (congrArg (fun f ↦ K.obj.map f.op x) (eq_toBase (f ≫ toBase q)))

variable [IsAlgClosed F]

theorem eq_zero_of_vanishesAt_base {s : K.obj.obj (op (base k F))}
    {P : PrimeSpectrum (base k F).ring} (h : VanishesAt K s P) : s = 0 := by
  obtain ⟨q, g, hg, ⟨Q, -⟩, h⟩ := h
  obtain rfl := eq_toBase g
  obtain ⟨f, -, hf, -⟩ := exists_section hg Q
  exact (congr($(K.obj.map_id _) s)).symm.trans
    ((congrArg (fun f ↦ K.obj.map f.op s) hf).symm.trans
      ((congr($(K.obj.map_comp (toBase q).op f.op) s)).trans
        ((congrArg (K.obj.map f.op) h).trans (map_zero _))))

theorem existsUnique_vanishesAt {p : LisseEtale (basePoint k) F} (hK : IsInverseImage K (toBase p))
    (s : K.obj.obj (op p)) (T : PrimeSpectrum p.ring) :
    ∃! x : K.obj.obj (op (base k F)), VanishesAt K (s - K.obj.map (toBase p).op x) T := by
  refine existsUnique_of_exists_of_unique ?_ fun x y hx hy ↦ ?_
  · obtain ⟨p', q, a, b, g, t, ha, hb, ⟨T, rfl⟩, e, h⟩ := (hK.sections T).1 s
    obtain rfl := eq_toBase b
    obtain ⟨f, hf, hf', hf''⟩ := exists_section hb (T.comap g.algHom.toRingHom)
    let x := K.obj.map f.op t
    refine ⟨x, vanishesAt_of_map ha ?_⟩
    have h₁ : K.obj.map a.op (s - K.obj.map (toBase p).op x) =
        K.obj.map g.op (t - K.obj.map (toBase q).op x) := by
      rw [map_sub, map_sub, h]
      exact congrArg (K.obj.map g.op t - ·)
        ((map_toBase a x).trans (map_toBase g x).symm)
    rw [h₁]
    refine vanishesAt_map g ⟨_, f, hf, ⟨(⊥ : PrimeSpectrum F), hf'' _⟩, ?_⟩
    rw [map_sub, sub_eq_zero]
    exact (congr($(K.obj.map_id _) x)).symm.trans
      ((congrArg (fun f ↦ K.obj.map f.op x) hf').symm.trans
        (congr($(K.obj.map_comp (toBase q).op f.op) x)))
  · have h := (vanishing K T).sub_mem hy hx
    rw [sub_sub_sub_cancel_left, ← map_sub] at h
    exact sub_eq_zero.1 (eq_zero_of_vanishesAt_base ((hK.sections T).2 _ h))

variable (hK : ∀ {p q : LisseEtale (basePoint k) F} (f : p ⟶ q), IsInverseImage K f)
include hK

/-- The value at a point of a section of a cartesian sheaf on the point. -/
def value {p : LisseEtale (basePoint k) F} (s : K.obj.obj (op p)) (T : PrimeSpectrum p.ring) :
    K.obj.obj (op (base k F)) :=
  (existsUnique_vanishesAt (hK (toBase p)) s T).choose

theorem value_eq_iff {p : LisseEtale (basePoint k) F} {s : K.obj.obj (op p)}
    {T : PrimeSpectrum p.ring} {x : K.obj.obj (op (base k F))} :
    value hK s T = x ↔ VanishesAt K (s - K.obj.map (toBase p).op x) T :=
  have h := existsUnique_vanishesAt (hK (toBase p)) s T
  ⟨fun e ↦ e ▸ h.choose_spec.1, fun hx ↦ h.unique h.choose_spec.1 hx⟩

theorem value_map {p q : LisseEtale (basePoint k) F} (f : p ⟶ q) (s : K.obj.obj (op q))
    (T : PrimeSpectrum p.ring) : value hK (K.obj.map f.op s) T = value hK s (spectrumMap f T) := by
  refine (value_eq_iff hK).2 ?_
  have h := vanishesAt_map f ((value_eq_iff hK).1 (rfl : value hK s (spectrumMap f T) = _))
  rwa [map_sub, map_toBase] at h

/-- The values of a section are a locally constant function. -/
def values (p : LisseEtale (basePoint k) F) :
    K.obj.obj (op p) →ₗ[R] LocallyConstant (PrimeSpectrum p.ring) (K.obj.obj (op (base k F))) where
  toFun s := ⟨value hK s, (IsLocallyConstant.iff_exists_open _).2 fun P ↦ by
    obtain ⟨q, f, hf, hP, h⟩ := (value_eq_iff hK).1 (rfl : value hK s P = _)
    refine ⟨_, (isOpenMap_spectrumMap hf).isOpen_range, hP, ?_⟩
    rintro _ ⟨Q, rfl⟩
    exact (value_eq_iff hK).2 ⟨q, f, hf, ⟨Q, rfl⟩, h⟩⟩
  map_add' s t := LocallyConstant.ext fun P ↦ (value_eq_iff hK).2 <| by
    have h := (vanishing K P).add_mem ((value_eq_iff hK).1 (rfl : value hK s P = _))
      ((value_eq_iff hK).1 (rfl : value hK t P = _))
    rwa [sub_add_sub_comm, ← map_add] at h
  map_smul' r s := LocallyConstant.ext fun P ↦ (value_eq_iff hK).2 <| by
    have h := (vanishing K P).smul_mem r ((value_eq_iff hK).1 (rfl : value hK s P = _))
    rwa [smul_sub, ← map_smul] at h

/-- A cartesian sheaf on the point is constant. -/
def toConstantSheaf : K ⟶ (constantSheaf _ F R).obj (K.obj.obj (op (base k F))) :=
  ⟨{ app p := ModuleCat.ofHom (values hK p.unop)
     naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun s ↦
      LocallyConstant.ext fun T ↦ value_map hK f.unop s T) }⟩

instance : IsIso (toConstantSheaf hK) := by
  have : Mono (toConstantSheaf hK) := mono_of_injective fun p ↦ (injective_iff_map_eq_zero _).2
    fun s (hs : values hK p.unop s = 0) ↦ eq_zero_of_vanishesAt fun P ↦ by
      have h := (value_eq_iff hK (x := 0)).1 (LocallyConstant.congr_fun hs P)
      rwa [map_zero, sub_zero] at h
  have : Epi (toConstantSheaf hK) := epi_of_locally fun p t ↦ by
    let t' : LocallyConstant (PrimeSpectrum p.ring) (K.obj.obj (op (base k F))) := t
    refine ⟨Presheaf.imageSieve (toConstantSheaf hK).hom t, fun P ↦ ?_, fun _ _ h ↦ h⟩
    obtain ⟨q, f, hf, hP, h⟩ := exists_isEtale_const t' P
    refine ⟨q, f, ⟨K.obj.map (toBase q).op (t' P), LocallyConstant.ext fun Q ↦ ?_⟩, hf, hP⟩
    exact ((value_eq_iff hK).2 (by
      rw [sub_self]
      exact (vanishing K Q).zero_mem)).trans (h Q).symm
  exact isIso_of_mono_of_epi _

theorem comp_toConstantSheaf {K' : Sheaf (lisseEtaleTopology (basePoint k) F) (ModuleCat.{0} R)}
    (hK' : ∀ {p q : LisseEtale (basePoint k) F} (f : p ⟶ q), IsInverseImage K' f) (ψ : K ⟶ K') :
    ψ ≫ toConstantSheaf hK' =
      toConstantSheaf hK ≫ (constantSheaf _ F R).map (ψ.hom.app (op (base k F))) :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun p ↦ ModuleCat.hom_ext <| LinearMap.ext
    fun s ↦ LocallyConstant.ext fun P ↦ (value_eq_iff hK').2 <| by
      have h := ((value_eq_iff hK).1 (rfl : value hK s P = _)).app ψ
      rw [map_sub] at h
      exact (congrArg (fun t ↦ VanishesAt K' (ψ.hom.app p s - t) P)
        congr($(ψ.hom.naturality (toBase p.unop).op) (value hK s P))).mp h

end Point

end WebsterWilliamson.Weil
